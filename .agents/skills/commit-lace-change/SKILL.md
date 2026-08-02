---
name: commit-lace-change
description: Commit one locally validated and reviewed Lace increment with clean Git hygiene, then publish it only through the repository's authorized integration workflow.
---

# Commit Lace Change

## Preconditions

Commit only when:

- The user directly authorized the operation or invoked an autonomous workflow
  that authorizes commits.
- The change is one coherent increment with its necessary source, tests,
  reference or implementation documentation, and durable rationale.
- Mandatory local checks passed, or review explicitly accepted a precisely
  documented waiver under `test-lace`.
- `review-lace-change` reports no required fixes for the exact staged snapshot.
- For a code increment, that exact review reports `Readability gate: passed`
  with evidence for every touched source file.
- Unrelated user or agent changes are excluded from the staged diff.
- `.agents/state/` remains ignored and unstaged.

Publishing the commit requires separate authority from creating it unless the
active workflow explicitly grants both.
Never force-push, rewrite published history, discard worktree changes, or use a
destructive command to make integration succeed.

## Workflow

1. Run `git status --short --branch` and confirm the intended branch and
   worktree state.
2. Fetch the configured upstream and verify that the staged candidate is still
   based on the intended integration point. If the upstream advanced, preserve
   local work, integrate through ordinary non-destructive Git operations,
   restage the candidate, and rerun validation and review.
3. Inspect `git diff --cached --stat`, `git diff --cached --name-status`, and the
   complete `git diff --cached`. Confirm that supplied acceptance criteria and
   required reference changes are represented where applicable.
4. Confirm there are no intended candidate edits left unstaged and that ignored
   scratch state and unrelated work are absent from the cached diff. Do not
   stage new content in the commit step; staging would create a new, unreviewed
   candidate.
5. Commit with a concise imperative subject and a body only when rationale or
   deliberate limitations would help a future reader.
6. When publication is authorized, deliver the commit through the repository's
   configured integration workflow and verify that the upstream contains the
   intended result.
7. Update a supplied external work item after integration when its transient
   delivery status would otherwise be stale.

If integration is rejected, inspect the upstream state and use the configured
workflow rather than weakening its protections.
A transient network or hosting failure is not a reason to abandon validated
work; preserve the commit and retry safely.

## Commit Message

Use a subject that names the delivered feature or maintenance increment:

```text
Add semantic declaration identities
```

Use the body for important outcome and scope boundaries:

```text
- Separates logical bindings from generic declaration content
- Covers nested specialization through public semantic tests
- Leaves conformance-specificity ranking outside this increment
```

Do not describe ignored journals, routine validation, review mechanics,
tracking operations, or publication mechanics in the commit message.
The message explains the durable project change.
