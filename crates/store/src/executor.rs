//! Scoped, ordered execution of coarse tasks

/// Runs independent tasks to completion, returning one result per input in input order
pub trait Executor: Sync {
    /// Maximum number of concurrent tasks
    fn parallelism(&self) -> usize;

    /// Runs each task exactly once and joins all work before returning
    fn par_chunks<T: Send, R: Send>(&self, tasks: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R>;
}

/// Standard library executor with a fixed worker limit
#[derive(Clone, Copy)]
pub struct Threads(pub usize);

impl Executor for Threads {
    fn parallelism(&self) -> usize {
        self.0.max(1)
    }

    fn par_chunks<T: Send, R: Send>(&self, tasks: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R> {
        if tasks.len() <= 1 || self.parallelism() == 1 {
            return tasks.into_iter().map(f).collect();
        }
        let size = tasks.len().div_ceil(self.parallelism());
        let mut tasks = tasks.into_iter();
        std::thread::scope(|scope| {
            let mut handles = Vec::new();
            let f = &f;
            while tasks.len() > 0 {
                let group: Vec<_> = tasks.by_ref().take(size).collect();
                handles.push(scope.spawn(move || group.into_iter().map(f).collect::<Vec<_>>()));
            }
            let mut out = Vec::new();
            for handle in handles {
                match handle.join() {
                    Ok(group) => out.extend(group),
                    Err(e) => std::panic::resume_unwind(e),
                }
            }
            out
        })
    }
}
