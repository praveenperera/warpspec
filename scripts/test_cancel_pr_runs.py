"""PR cancellation must not depend on a shared commit alone."""

import unittest
from unittest.mock import call, patch
from urllib.error import HTTPError

import cancel_pr_runs as ci


def event(merged=False):
    return {"action": "closed", "pull_request": {
        "state": "closed", "merged": merged, "number": 23,
        "head": {"repo": {"full_name": "fork/app"}, "ref": "work", "sha": "abc"}}}


def run(number, **fields):
    return {"id": number, "status": "queued", "event": "pull_request",
            "head_repository": {"full_name": "fork/app"}, "head_branch": "work",
            "head_sha": "abc", "pull_requests": [{"number": 23}], **fields}


class Cancellation(unittest.TestCase):
    def test_close_and_merge_cancel_older_commits_but_not_another_pr_or_event(self):
        runs = [run(1), run(2, status="in_progress", head_sha="old"),
                run(3, status="waiting"), run(4, status="requested"), run(5, status="pending"),
                run(6, pull_requests=[{"number": 24}]), run(7, status="completed"), run(8),
                run(9, event="push", head_branch="master"), run(10, event="merge_group"),
                run(11, event="schedule"), run(12, event="workflow_dispatch"),
                run(13, event="push", head_branch="v1.0.0"), run(14, event="pull_request_target")]
        for merged in (False, True):
            with self.subTest(merged=merged), patch.object(ci, "active_runs", return_value=runs), \
                    patch.object(ci, "github") as api:
                ci.cancel_closed(ci.ClosedPullRequest.from_event(event(merged)), 8)
                self.assertEqual(api.call_args_list, [call(f"/{i}/cancel", "POST") for i in range(1, 6)])

    def test_empty_fork_links_require_all_three_fields(self):
        pr = ci.ClosedPullRequest.from_event(event())
        fork = run(1, pull_requests=[])
        self.assertTrue(pr.owns(fork))
        for change in [{"head_sha": "old"}, {"head_branch": "other"}, {"head_repository": None},
                       {"head_repository": {"full_name": "other/app"}}, {"event": "push"},
                       {"pull_requests": [{"number": 24}]}, {"pull_requests": None}]:
            self.assertFalse(pr.owns(fork | change), change)
        del fork["pull_requests"]
        self.assertFalse(pr.owns(fork))

    def test_pagination_and_completion_during_cancel(self):
        conflict = HTTPError("url", 409, "finished", {}, None)
        pages = [[run(1)] * 100, [run(2)]] + [[] for _ in ci.ACTIVE[1:]]
        with patch.object(ci, "github", side_effect=[*pages, conflict, None]) as api:
            ci.cancel_closed(ci.ClosedPullRequest.from_event(event()), 3)
            self.assertEqual(api.call_args_list[-2:], [call("/1/cancel", "POST"), call("/2/cancel", "POST")])

    def test_open_pr_is_not_a_cancellation_request(self):
        opened = event()
        opened["pull_request"]["state"] = "open"
        with self.assertRaises(ValueError):
            ci.ClosedPullRequest.from_event(opened)
