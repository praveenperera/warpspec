#!/usr/bin/env bash
# ci_cold_cache.sh JOB FOLDER says in the job summary when rust-cache restored nothing into FOLDER,
# so that a run without its cache is not read as slower checks. It never fails the job
set -uo pipefail
[ -d "$2" ] && exit 0
size=$(gh api "repos/$GITHUB_REPOSITORY/actions/cache/usage" \
  --jq '.active_caches_size_in_bytes / 1e8 | round / 10 | "\(.) GB"' 2> /dev/null) && [ -n "$size" ] || size="an unknown size"
text="No cache for $1, which compiles every dependency again. The caches of this repository take $size, and GitHub removes old ones above 10 GB."
echo "::notice title=No cache for $1::$text"
echo "$text" >> "$GITHUB_STEP_SUMMARY"
