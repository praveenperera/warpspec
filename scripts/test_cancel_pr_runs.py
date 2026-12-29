"""PR cancellation must not depend on a shared commit alone."""

import unittest
from unittest.mock import call, patch
from urllib.error import HTTPError

import cancel_pr_runs as ci

CLOSED = {"state": "closed"}
READ_PR = call("pulls/23")


def event(merged=False):
    return {"action": "closed", "pull_request": {
        "state": "closed", "merged": merged, "number": 23,
        "closed_at": "2026-12-28T12:00:00Z",
        "head": {"repo": {"full_name": "fork/app"}, "ref": "work", "sha": "abc"}}}


def run(number, **fields):
    return {"id": number, "status": "queued", "event": "pull_request",
            "created_at": "2026-12-28T11:58:00Z",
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
                    patch.object(ci, "github", return_value=CLOSED) as api:
                ci.cancel_closed(ci.ClosedPullRequest.from_event(event(merged)), 8)
                cancellations = [call(f"actions/runs/{i}/cancel", "POST") for i in range(1, 6)]
                self.assertEqual(api.call_args_list, [READ_PR, READ_PR, *cancellations])

    def test_reopened_before_or_during_listing_cancels_nothing(self):
        for states in [[{"state": "open"}], [CLOSED, {"state": "open"}]]:
            with self.subTest(states=states), patch.object(ci, "active_runs", return_value=[run(1)]) as listing, \
                    patch.object(ci, "github", side_effect=states) as api:
                ci.cancel_closed(ci.ClosedPullRequest.from_event(event()), 8)
                self.assertEqual(listing.call_count, len(states) - 1)
                self.assertEqual(api.call_args_list, [READ_PR] * len(states))

    def test_close_time_limits_linked_and_fork_runs_in_utc(self):
        runs = [run(1), run(2, created_at="2026-12-28T06:00:00-06:00"),
                run(3, created_at="2026-12-28T12:00:00.001Z"),
                run(4, pull_requests=[], created_at="2026-12-28T06:00:01-06:00"),
                run(5, created_at=None)]
        with patch.object(ci, "active_runs", return_value=runs), \
                patch.object(ci, "github", return_value=CLOSED) as api:
            ci.cancel_closed(ci.ClosedPullRequest.from_event(event()), 8)
            self.assertEqual(api.call_args_list, [
                READ_PR, READ_PR, call("actions/runs/1/cancel", "POST"), call("actions/runs/2/cancel", "POST")
            ])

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
        responses = [{"workflow_runs": page} for page in pages]
        with patch.object(ci, "github", side_effect=[CLOSED, *responses, CLOSED, conflict, None]) as api:
            ci.cancel_closed(ci.ClosedPullRequest.from_event(event()), 3)
            self.assertEqual(api.call_args_list[-2:], [call("actions/runs/1/cancel", "POST"),
                                                       call("actions/runs/2/cancel", "POST")])

    def test_open_pr_is_not_a_cancellation_request(self):
        opened = event()
        opened["pull_request"]["state"] = "open"
        with self.assertRaises(ValueError):
            ci.ClosedPullRequest.from_event(opened)
