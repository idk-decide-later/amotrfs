#include <linux/module.h>
#include <linux/fs.h>
#include <linux/pagemap.h>
#include <linux/init.h>
#include <linux/namei.h>
#include <linux/slab.h>
#include <linux/time64.h>
#include <linux/string.h>
#include <linux/timer.h>
#include <linux/kernel.h>
#include <linux/uaccess.h>
#include <linux/dcache.h>
#include <linux/stat.h>
#include <linux/mutex.h>

#define AMORTFS_MAGIC 0x20240407

struct amort_asset {
    struct list_head list;
    struct inode *initial_inode;
    char *name;
    unsigned long long initial_cost;
    unsigned long long years_total;
    unsigned long long start_year;
    unsigned long long current_price;
    int active;
    time64_t writtenoff_time;
    umode_t mode;
    uid_t uid;
    gid_t gid;
    struct mutex lock;
};

struct amortfs_file {
    char *name;
    char *data;
    size_t size;
    struct list_head list;
    struct amort_asset *asset;
    int is_directory;
    struct list_head children;
};

struct amortfs_dir_entry {
    char *name;
    struct inode *inode;
    struct list_head list;
};

static struct timer_list amort_timer;
static LIST_HEAD(amort_list);
static DEFINE_SPINLOCK(amort_lock);

static unsigned long long get_current_year(void)
{
    return ktime_get_real_seconds() / 60;
}

static void amortfs_cleanup_all_assets(void)
{
    struct amort_asset *asset, *tmp;
    unsigned long flags;
    
    spin_lock_irqsave(&amort_lock, flags);
    list_for_each_entry_safe(asset, tmp, &amort_list, list) {
        list_del(&asset->list);
        if (asset->name)
            kfree(asset->name);
        mutex_destroy(&asset->lock);
        kfree(asset);
    }
    spin_unlock_irqrestore(&amort_lock, flags);
}

static void update_asset_price(struct amort_asset *asset)
{
    unsigned long long now_year;
    unsigned long long years_passed;
    
    if (!asset || !asset->active)
        return;
    
    mutex_lock(&asset->lock);
    now_year = get_current_year();
    
    if (now_year < asset->start_year)
        years_passed = 0;
    else
        years_passed = now_year - asset->start_year;
    
    if (years_passed >= asset->years_total) {
        asset->current_price = 0;
        asset->active = 0;
        asset->writtenoff_time = ktime_get_real_seconds();
    } else {
        asset->current_price = asset->initial_cost * 
            (asset->years_total - years_passed) / asset->years_total;
    }
    
    mutex_unlock(&asset->lock);
}

static void amort_timer_callback(struct timer_list *t)
{
    struct amort_asset *asset, *tmp;
    unsigned long flags;
    
    spin_lock_irqsave(&amort_lock, flags);
    list_for_each_entry_safe(asset, tmp, &amort_list, list) {
        update_asset_price(asset);
    }
    spin_unlock_irqrestore(&amort_lock, flags);
    
    mod_timer(&amort_timer, jiffies + HZ);
}

static ssize_t amortfs_read_file(struct file *file, char __user *buf,
                                  size_t len, loff_t *off);
static ssize_t amortfs_write_file(struct file *file, const char __user *buf,
                                   size_t len, loff_t *off);

static const struct file_operations amortfs_file_ops = {
    .owner = THIS_MODULE,
    .read = amortfs_read_file,
    .write = amortfs_write_file,
    .llseek = default_llseek,
};

static struct dentry *amortfs_lookup(struct inode *parent, struct dentry *dentry,
                                     unsigned int flags);
static int amortfs_mkdir(struct user_namespace *mnt_userns, struct inode *dir,
                         struct dentry *dentry, umode_t mode);
static int amortfs_create(struct user_namespace *mnt_userns, struct inode *dir,
                         struct dentry *dentry, umode_t mode, bool excl);
static int amortfs_unlink(struct inode *dir, struct dentry *dentry);

static struct inode *amortfs_get_inode(struct super_block *sb, umode_t mode, const char *name)
{
    struct inode *inode;
    struct amortfs_file *file;
    
    inode = new_inode(sb);
    if (!inode)
        return NULL;
    
    inode->i_mode = mode;
    inode->i_atime = inode->i_mtime = inode->i_ctime = current_time(inode);
    inode->i_ino = get_next_ino();
    
    file = kmalloc(sizeof(*file), GFP_KERNEL);
    if (!file) {
        iput(inode);
        return NULL;
    }
    
    memset(file, 0, sizeof(*file));
    file->name = kstrdup(name ? name : "", GFP_KERNEL);
    file->data = NULL;
    file->size = 0;
    file->asset = NULL;
    file->is_directory = S_ISDIR(mode);
    INIT_LIST_HEAD(&file->list);
    INIT_LIST_HEAD(&file->children);
    
    inode->i_private = file;
    
    if (S_ISREG(mode)) {
        inode->i_fop = &amortfs_file_ops;
        inode->i_size = 0;
    } else if (S_ISDIR(mode)) {
        inode->i_op = &simple_dir_inode_operations;
        inode->i_fop = &simple_dir_operations;
    }
    
    return inode;
}

static void add_virtual_file(struct inode *dir, const char *name)
{
    struct amortfs_file *parent_file = dir->i_private;
    struct amortfs_dir_entry *entry;
    struct inode *virt_inode;
    
    if (!parent_file || !parent_file->is_directory)
        return;
    
    list_for_each_entry(entry, &parent_file->children, list) {
        if (strcmp(entry->name, name) == 0)
            return;
    }
    
    virt_inode = amortfs_get_inode(dir->i_sb, S_IFREG | 0444, name);
    if (!virt_inode)
        return;
    
    if (parent_file->asset) {
        struct amortfs_file *virt_file = virt_inode->i_private;
        virt_file->asset = parent_file->asset;
    }
    
    entry = kmalloc(sizeof(*entry), GFP_KERNEL);
    if (entry) {
        entry->name = kstrdup(name, GFP_KERNEL);
        entry->inode = virt_inode;
        list_add(&entry->list, &parent_file->children);
    }
}

static ssize_t amortfs_read_file(struct file *file, char __user *buf,
                                  size_t len, loff_t *off)
{
    struct amortfs_file *afile = file->f_inode->i_private;
    struct amort_asset *asset = afile ? afile->asset : NULL;
    char price_str[32];
    char writtenoff_str[128];
    const char *content = NULL;
    size_t content_len = 0;
    
    if (afile && strcmp(afile->name, "price") == 0 && asset) {
        update_asset_price(asset);
        mutex_lock(&asset->lock);
        if (asset->active) {
            snprintf(price_str, sizeof(price_str), "%llu\n", asset->current_price);
        } else {
            snprintf(price_str, sizeof(price_str), "0\n");
        }
        content = price_str;
        content_len = strlen(content);
        mutex_unlock(&asset->lock);
    } else if (afile && strcmp(afile->name, "writtenoff") == 0 && asset) {
        update_asset_price(asset);
        mutex_lock(&asset->lock);
        if (!asset->active && asset->writtenoff_time > 0) {
            snprintf(writtenoff_str, sizeof(writtenoff_str), 
                     "Asset written off at time %lld\n", asset->writtenoff_time);
        } else {
            snprintf(writtenoff_str, sizeof(writtenoff_str), "Not written off yet\n");
        }
        content = writtenoff_str;
        content_len = strlen(content);
        mutex_unlock(&asset->lock);
    } else if (afile && afile->data) {
        content = afile->data;
        content_len = afile->size;
    }
    
    if (!content || *off >= content_len)
        return 0;
    
    if (*off + len > content_len)
        len = content_len - *off;
    
    if (copy_to_user(buf, content + *off, len))
        return -EFAULT;
    
    *off += len;
    return len;
}

static ssize_t amortfs_write_file(struct file *file, const char __user *buf,
                                   size_t len, loff_t *off)
{
    struct inode *inode = file->f_inode;
    struct amortfs_file *afile = inode->i_private;
    char *new_data;
    char *kernel_buf;
    unsigned long long cost, years;
    struct amort_asset *asset;
    unsigned long flags;
    struct dentry *dentry;
    struct inode *parent_inode;
    
    if (!afile)
        return -ENOENT;
    
    if (strcmp(afile->name, "price") == 0 || 
        strcmp(afile->name, "writtenoff") == 0) {
        return -EPERM;
    }
    
    kernel_buf = kmalloc(len + 1, GFP_KERNEL);
    if (!kernel_buf)
        return -ENOMEM;
    
    if (copy_from_user(kernel_buf, buf, len)) {
        kfree(kernel_buf);
        return -EFAULT;
    }
    kernel_buf[len] = '\0';
    
    if (*off + len > afile->size) {
        new_data = krealloc(afile->data, *off + len + 1, GFP_KERNEL);
        if (!new_data) {
            kfree(kernel_buf);
            return -ENOMEM;
        }
        afile->data = new_data;
        afile->size = *off + len;
    }
    
    memcpy(afile->data + *off, kernel_buf, len);
    
    *off += len;
    inode->i_size = max(inode->i_size, (loff_t)afile->size);
    inode->i_mtime = current_time(inode);
    
    if (strcmp(afile->name, "initial") == 0 && afile->data && !afile->asset) {
        if (sscanf(afile->data, "%llu %llu", &cost, &years) == 2) {
            asset = kmalloc(sizeof(*asset), GFP_KERNEL);
            if (asset) {
                memset(asset, 0, sizeof(*asset));
                mutex_init(&asset->lock);
                asset->initial_cost = cost;
                asset->years_total = years;
                asset->start_year = get_current_year();
                asset->current_price = cost;
                asset->active = 1;
                asset->initial_inode = inode;
                asset->name = kstrdup(afile->name, GFP_KERNEL);
                asset->mode = inode->i_mode & 0777;
                asset->uid = from_kuid(current_user_ns(), inode->i_uid);
                asset->gid = from_kgid(current_user_ns(), inode->i_gid);
                asset->writtenoff_time = 0;
                
                spin_lock_irqsave(&amort_lock, flags);
                list_add(&asset->list, &amort_list);
                spin_unlock_irqrestore(&amort_lock, flags);
                
                afile->asset = asset;
                
                dentry = file->f_path.dentry;
                if (dentry && dentry->d_parent) {
                    parent_inode = d_inode(dentry->d_parent);
                    if (parent_inode) {
                        struct amortfs_file *parent_file = parent_inode->i_private;
                        if (parent_file) {
                            parent_file->asset = asset;
                        }
                        add_virtual_file(parent_inode, "price");
                    }
                }
                
                printk(KERN_INFO "amortfs: created asset for %s (cost=%llu, years=%llu)\n", 
                       afile->name, cost, years);
            }
        }
    }
    
    kfree(kernel_buf);
    return len;
}

static int amortfs_create(struct user_namespace *mnt_userns, struct inode *dir,
                         struct dentry *dentry, umode_t mode, bool excl)
{
    struct inode *inode;
    struct amortfs_file *parent_file = dir->i_private;
    struct amortfs_dir_entry *entry;
    
    printk(KERN_INFO "amortfs: create called for '%s'\n", dentry->d_name.name);
    
    inode = amortfs_get_inode(dir->i_sb, S_IFREG | mode, dentry->d_name.name);
    if (!inode)
        return -ENOSPC;
    
    if (parent_file && parent_file->is_directory) {
        entry = kmalloc(sizeof(*entry), GFP_KERNEL);
        if (entry) {
            entry->name = kstrdup(dentry->d_name.name, GFP_KERNEL);
            entry->inode = inode;
            list_add(&entry->list, &parent_file->children);
            printk(KERN_INFO "amortfs: added file '%s' to directory\n", dentry->d_name.name);
        }
    }
    
    d_instantiate(dentry, inode);
    return 0;
}

static int amortfs_mkdir(struct user_namespace *mnt_userns, struct inode *dir,
                         struct dentry *dentry, umode_t mode)
{
    struct inode *inode;
    struct amortfs_file *parent_file = dir->i_private;
    struct amortfs_dir_entry *entry;
    
    printk(KERN_INFO "amortfs: mkdir called for '%s'\n", dentry->d_name.name);
    
    inode = amortfs_get_inode(dir->i_sb, S_IFDIR | mode, dentry->d_name.name);
    if (!inode)
        return -ENOSPC;
    
    inode->i_op = &simple_dir_inode_operations;
    inode->i_fop = &simple_dir_operations;
    
    if (parent_file && parent_file->is_directory) {
        entry = kmalloc(sizeof(*entry), GFP_KERNEL);
        if (entry) {
            entry->name = kstrdup(dentry->d_name.name, GFP_KERNEL);
            entry->inode = inode;
            list_add(&entry->list, &parent_file->children);
            printk(KERN_INFO "amortfs: added directory '%s'\n", dentry->d_name.name);
        }
    }
    
    d_instantiate(dentry, inode);
    return 0;
}

static int amortfs_unlink(struct inode *dir, struct dentry *dentry)
{
    struct inode *inode = dentry->d_inode;
    struct amortfs_file *file = inode->i_private;
    struct amortfs_file *parent_file = dir->i_private;
    struct amort_asset *asset;
    struct amortfs_dir_entry *entry, *tmp;
    unsigned long flags;
    
    if (!file)
        return -ENOENT;
    
    if (strcmp(file->name, "price") == 0 || 
        strcmp(file->name, "writtenoff") == 0) {
        return -EPERM;
    }
    
    if (parent_file) {
        list_for_each_entry_safe(entry, tmp, &parent_file->children, list) {
            if (strcmp(entry->name, dentry->d_name.name) == 0) {
                list_del(&entry->list);
                kfree(entry->name);
                kfree(entry);
                break;
            }
        }
    }
    
    if (file->asset) {
        asset = file->asset;
        spin_lock_irqsave(&amort_lock, flags);
        list_del(&asset->list);
        spin_unlock_irqrestore(&amort_lock, flags);
        kfree(asset->name);
        kfree(asset);
        file->asset = NULL;
    }
    
    kfree(file->name);
    kfree(file->data);
    kfree(file);
    
    clear_nlink(inode);
    d_drop(dentry);
    
    return 0;
}

static struct dentry *amortfs_lookup(struct inode *parent, struct dentry *dentry,
                                     unsigned int flags)
{
    struct inode *inode = NULL;
    struct amortfs_file *parent_file = parent->i_private;
    struct amortfs_dir_entry *entry;
    
    printk(KERN_INFO "amortfs: lookup called for '%s'\n", dentry->d_name.name);
    
    if (parent_file && parent_file->is_directory) {
        list_for_each_entry(entry, &parent_file->children, list) {
            if (strcmp(entry->name, dentry->d_name.name) == 0) {
                inode = entry->inode;
                if (inode) {
                    inode = igrab(inode);
                    d_add(dentry, inode);
                    return NULL;
                }
            }
        }
    }
    
    // Не создаём файлы в lookup - только возвращаем NULL
    d_add(dentry, NULL);
    return NULL;
}

static int amortfs_iterate(struct file *file, struct dir_context *ctx)
{
    struct inode *inode = file->f_inode;
    struct amortfs_file *dir_file = inode->i_private;
    struct amortfs_dir_entry *entry;
    struct amort_asset *asset = NULL;
    int pos = 2;
    
    if (!dir_file || !dir_file->is_directory)
        return -ENOTDIR;
    
    if (ctx->pos == 0) {
        if (!dir_emit(ctx, ".", 1, inode->i_ino, DT_DIR))
            return 0;
        ctx->pos = 1;
    }
    
    if (ctx->pos == 1) {
        if (!dir_emit(ctx, "..", 2, inode->i_sb->s_root->d_inode->i_ino, DT_DIR))
            return 0;
        ctx->pos = 2;
    }
    
    list_for_each_entry(entry, &dir_file->children, list) {
        if (ctx->pos == pos) {
            umode_t mode = entry->inode->i_mode;
            int dtype = S_ISDIR(mode) ? DT_DIR : DT_REG;
            if (!dir_emit(ctx, entry->name, strlen(entry->name), 
                         entry->inode->i_ino, dtype))
                return 0;
            ctx->pos = ++pos;
            return 0;
        }
        pos++;
    }
    
    if (dir_file->asset) {
        asset = dir_file->asset;
        update_asset_price(asset);
        
        if (ctx->pos == pos) {
            if (!dir_emit(ctx, "price", 5, inode->i_ino, DT_REG))
                return 0;
            ctx->pos = ++pos;
        }
        
        if (!asset->active && ctx->pos == pos) {
            if (!dir_emit(ctx, "writtenoff", 10, inode->i_ino, DT_REG))
                return 0;
            ctx->pos = ++pos;
        }
    }
    
    return 0;
}

static const struct inode_operations amortfs_dir_inode_ops = {
    .lookup = amortfs_lookup,
    .mkdir = amortfs_mkdir,
    .create = amortfs_create,
    .unlink = amortfs_unlink,
};

static const struct file_operations amortfs_dir_ops = {
    .owner = THIS_MODULE,
    .iterate = amortfs_iterate,
};

static const struct super_operations amortfs_super_ops = {
    .statfs = simple_statfs,
    .drop_inode = generic_delete_inode,
};

static int amortfs_fill_super(struct super_block *sb, void *data, int silent)
{
    struct inode *root_inode;
    
    sb->s_magic = AMORTFS_MAGIC;
    sb->s_op = &amortfs_super_ops;
    sb->s_time_gran = 1;
    sb->s_blocksize = PAGE_SIZE;
    sb->s_blocksize_bits = PAGE_SHIFT;
    
    root_inode = amortfs_get_inode(sb, S_IFDIR | 0755, "root");
    if (!root_inode)
        return -ENOMEM;
    
    root_inode->i_op = &amortfs_dir_inode_ops;
    root_inode->i_fop = &amortfs_dir_ops;
    
    sb->s_root = d_make_root(root_inode);
    if (!sb->s_root) {
        iput(root_inode);
        return -ENOMEM;
    }
    
    return 0;
}

static struct dentry *amortfs_mount(struct file_system_type *fs_type, int flags,
                                    const char *dev_name, void *data)
{
    return mount_nodev(fs_type, flags, data, amortfs_fill_super);
}

static struct file_system_type amortfs_type = {
    .owner = THIS_MODULE,
    .name = "amortfs",
    .mount = amortfs_mount,
    .kill_sb = kill_litter_super,
};

static int __init amortfs_init(void)
{
    int ret;
    
    ret = register_filesystem(&amortfs_type);
    if (ret)
        return ret;
    
    timer_setup(&amort_timer, amort_timer_callback, 0);
    mod_timer(&amort_timer, jiffies + HZ);
    
    printk(KERN_INFO "amortfs: module initialized\n");
    return 0;
}

static void __exit amortfs_exit(void)
{
    del_timer_sync(&amort_timer);
    amortfs_cleanup_all_assets();
    unregister_filesystem(&amortfs_type);
    printk(KERN_INFO "amortfs: module unloaded\n");
}

module_init(amortfs_init);
module_exit(amortfs_exit);

MODULE_LICENSE("GPL");
MODULE_DESCRIPTION("Amortization filesystem");
MODULE_AUTHOR("Developer");
MODULE_VERSION("2.0");
