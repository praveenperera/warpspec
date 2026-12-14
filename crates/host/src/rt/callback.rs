//! The model ABI calls the runtime synchronously without a worker argument

use super::Worker;
use std::cell::Cell;

thread_local! {
    static ACTIVE: Cell<*const Worker> = const { Cell::new(std::ptr::null()) };
}

impl Worker {
    /// Borrows this worker for synchronous model callbacks on the calling thread
    pub fn scope<T>(&self, run: impl FnOnce() -> T) -> T {
        struct Restore(*const Worker);
        impl Drop for Restore {
            fn drop(&mut self) {
                ACTIVE.set(self.0);
            }
        }
        let _restore = Restore(ACTIVE.replace(self));
        run()
    }
}

pub(super) fn with<T>(run: impl FnOnce(&Worker) -> T) -> T {
    let worker = ACTIVE.get();
    assert!(!worker.is_null(), "model callback outside a worker scope");
    // SAFETY: scope borrows the worker until Restore removes the pointer, even
    // on unwind. Only this thread sees it, and the borrow cannot escape run
    run(unsafe { &*worker })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn callbacks_restore_the_outer_worker_on_unwind() {
        let outer = Worker::default();
        outer.set_level(Some(7));
        outer.scope(|| {
            assert_eq!(super::super::level(), 7);
            assert!(std::panic::catch_unwind(|| {
                let inner = Worker::default();
                inner.set_level(Some(12));
                inner.scope(|| {
                    assert_eq!(super::super::level(), 12);
                    panic!("end inner scope")
                });
            }).is_err());
            assert_eq!(super::super::level(), 7);
            std::thread::spawn(|| assert!(ACTIVE.get().is_null())).join().unwrap();
        });
        assert!(ACTIVE.get().is_null());
    }
}
