"""Name how each check was answered from the typed fields of its JSON report."""


def classify(killed, report):
    """The one class a model falls in, named as `cargo xtask bench jit-coverage` names it.

    `killed` is the limit Arena stopped the run at, empty if none, and `report` is empty when
    the check printed no JSON.
    """
    if killed:
        return "timed_out" if killed == "timeout" else "killed"
    result = report.get("result")
    if result is None:
        return "faulted"
    if result == "stopped":
        reason = (report.get("error") or {}).get("reason")
        return "refused" if reason in ("unsupported", "unsettled") else "stopped"
    tier = report.get("tier0") or {}
    # an adopted probe can answer in place of a declined compiled search, which is a takeover
    if tier.get("outcome") == "fallback":
        return "fallback:" + (tier.get("fallback_kind") or "unreported")
    if report.get("speculative"):
        return "race_winner"
    backend = report.get("cpu_backend")
    if backend == "interp":
        return "interp"
    if backend or report.get("backend"):
        return "compiled"
    return "settled"
