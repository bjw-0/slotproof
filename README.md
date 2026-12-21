# Slotproof

**Code Olympics Winter Championship 2026 · Precision · Solo**

When can a new GPU job run without exhausting memory? Slotproof shows the first feasible time and provides a checkable reason for every earlier rejection. All reservations are hypothetical. It runs offline without telemetry, dependencies, models, accounts or GPU access.

## Try it

Download [index.html](index.html) as a raw file and open it in a modern browser with BigInt support. That file is the entire build. Choose one of three examples, or paste a ledger and press **Check schedule**.

## Verify a downloaded result

1. Choose **One byte over** and click **Download certificate**. The file includes the full input, including comments. Review it before sharing.
2. Put the downloaded file beside [verify.mjs](verify.mjs) and run `node verify.mjs slotproof.json` with Node 22 or 24. These two files suffice. Expect an earliest start of 0 seconds and a minimum increase of 2,097,152 bytes.
3. Change the quoted extra byte count to 2097153. The checker rejects it because one byte less works. Restore the answer in the app to export a fresh copy.

When checking someone else's result, supply your own input with `node verify.mjs slotproof.json original.txt`. This compares the full ledger including comments, spaces and trailing newlines, allowing LF and CRLF to match. Without that file the result applies only to the embedded ledger. A certificate establishes a scheduling claim, not who created it.

The format is compact JSON in the exact field order `format`, `ledger`, `start`, `extra`, `intervals`, optionally followed by one LF. Version `slotproof/1` uses decimal strings throughout. Each interval contains its exclusive end and occupied bytes. The first begins at FROM and each subsequent one begins at the previous end. Duplicate keys, unknown fields and noncanonical encodings fail validation.

The standalone checker uses a separate character reader and sorted event list. It checks all existing reservations for overload, matches every interval boundary and load, then scans forbidden starts. A blocking interval [a,b) excludes integer starts from a − duration + 1 through b − 1. The first uncovered start must match the claim. For positive extra capacity, reducing it by one byte must leave no legal start. Sorting costs O(n log n), with O(n) additional storage. The checker never imports the app or runs certificate content.

## Run everything

From the checkout root on Linux x86-64, run

```sh
bash check.sh
```

Use Node.js 22 or 24 with npm, Bash, curl, GNU tar, sha256sum, zstd and a system capable of running headless Chromium. Allow network access and about 3 GiB of free space in the user cache. The script uses Lean 4.19.0 on PATH when available. Otherwise it downloads that release from GitHub and verifies the archive digest. It installs locked browser test dependencies in a temporary directory, runs the app offline and removes that directory on exit. Set `XDG_CACHE_HOME` to select another cache location or `CHROME_BIN` to select a local Chromium executable.

The five stages run the test suite with coverage, compare the parser to an independent reader and test certificates, inject faults, check the Lean file with generated examples and exercise the browser. The first failing stage stops the script. No account or hosted runner is needed.

For a quick offline check with only Node.js, run

```sh
node --test test.mjs
```

### Optional audits

| Command | What it checks |
| --- | --- |
| `node coverage.mjs` | Runs the suite and checks that V8 recorded both embedded logic scripts, with no unexecuted ranges. |
| `node --test certificate.test.mjs` | Checks 972 schedules against brute force, malformed and altered certificates, and a 20,000-interval trace. |
| `node mutations.mjs` | Introduces 10 planner faults and 14 verifier faults in disposable copies. |
| `node bridge.mjs` | Uses Lean 4.19.0 on PATH to check the theorems and 163 concrete JavaScript results. |

The HTML file is the source of truth. Tests load the engine and verifier in separate JavaScript contexts. A default Node coverage report can list no files and still show 100%. The coverage audit reads the named scripts directly from V8 data and fails if either is missing. V8 ranges vary by runtime. They exclude browser rendering and do not measure every combination of conditions.

## Try to fool the verifier

Open **Challenge the answer** below the result. The two fields claim the smallest increase in device capacity and the earliest start possible with that increase. Changing them leaves the original schedule intact.

| Example | Start (s) | Extra bytes | What the independent check finds |
| --- | ---: | ---: | --- |
| Busy GPU | 25 | 0 | A conflict at second 42 |
| Busy GPU | 61 | 0 | Second 60 already works |
| One byte over | 0 | 2097151 | A conflict at second 0 |
| One byte over | 0 | 2097153 | One byte less works |
| One byte over | 0 | 2097152 | Verified. No earlier or cheaper solution exists. |

Use **Restore answer** to recheck the original. Values must be unsigned decimal integers with no leading zeros. Start times allow 30 digits. Extra capacity allows 44 digits to accommodate rounded binary units in bytes.

### Why two capacity checks suffice

The verifier shares the ledger parser and its rounding rules. It independently sorts arrivals and releases and merges the two lists, releasing first at ties. It checks the proposed slot while tracking uninterrupted free runs at the proposed capacity and, for positive increases, at one byte less. A smaller device cannot fit anything that fails on a larger one. This proves the minimum without repeating the planner’s maximum queue or searching every possible byte count.

The verifier only receives parsed reservations and the two claimed numbers. It checks the decision, leaving the displayed rejection rows to the certificate tests. It takes O(n log n) time and O(n) memory. The tests load it in isolation without the planner and compare 24,300 claims with per-second enumeration on a four-second grid. They also try the correct increase and one extra byte on each of 600 larger schedules.

The mutation audit runs four focused tests per group against an unchanged baseline, then repeats with each selected fault. For example, a change from ≤ to < at a release tie can reject a legal handoff. Detecting the selected faults leaves other possible mistakes untested.

## A gap that looks big enough

```text
gpu 24GiB 2MiB
job model 0 120 10GiB
job prefill 0 25 9GiB
job eval 42 60 8GiB
job draft 95 115 9GiB
ask 0 120 30 7GiB
```

The request needs 30 continuous seconds. Seconds 0–24 are blocked by prefill. The gap from 25 until 42 lasts just 17 seconds, so even a job starting at 25 would hit the next overload. The first valid start is 60. The job finishes at 90 with five seconds to spare before draft starts.

### Inspect a specific start

In **Busy GPU**, enter **25** under **Try a start time** and press **Inspect**. The job would run until 55. At second 42, model and eval together reserve 18 GiB. The new job needs 7 GiB, so the 24 GiB device is short by 1 GiB. Expand the list to see those two reservations. Try **60** to see a feasible start with 7 GiB still allocatable.

The inspector reports the first conflicting second separately from the earliest peak. The capacity increase for a chosen start covers its worst shortage. The schedule’s minimum increase, shown only for exhausted windows, considers every legal start. The interval ledger counts whole pages available before the new request. A partial page cannot be allocated.

## Input contract

- Use ASCII, one record per line. LF and CRLF work. Spaces and tabs separate fields. Blank lines and whole lines starting with # after trimming are ignored. No inline comments. Input is limited to 524,288 UTF-16 code units before normalization.
- First record is exactly one **gpu CAPACITY PAGE**. Page size in bytes is a positive power of two no larger than capacity. Each reservation independently rounds up to whole pages. A partial last page cannot hold an allocation.
- Up to 10,000 **job ID START END SIZE** records. Unique case-sensitive IDs start with an ASCII letter, followed by up to 31 ASCII letters, digits, underscores or hyphens. Start is strictly less than end.
- Exactly one **ask FROM UNTIL DURATION SIZE** after the header, in any order relative to jobs. Duration is positive and must fit the window. The latest possible finish is UNTIL. Time values are nonnegative whole seconds. Endpoints are half-open, so release and acquisition can share a timestamp.
- Integers are unsigned decimal, 1–30 digits, without leading zeroes except 0. Memory is a positive integer immediately followed by B, KiB, MiB, GiB or TiB. No fractions, GB, scientific notation or implicit units.
- A plan with an existing overload anywhere is invalid, even outside the requested window. A well-formed request larger than the GPU returns no feasible start. The exact byte shortfall measures excess over physical capacity after rounding.

## Why the certificate works

Group allocation and release deltas by timestamp, including both bounds of the requested window. Sweep in ascending time. Between successive events usage is constant. Keep the earliest start still under consideration. On encountering a blocking interval [t, e), a candidate finishing by t has already succeeded. Otherwise every remaining start s before e has s + duration > t and s < e. It must overlap the blocker. Report those integer starts, clipped to the latest legal start, with the blocking interval and excess bytes. Advance directly to e. At the end the remaining free suffix either fits or exhausts the search.

Sorting dominates at O(n log n) time with O(n) storage. All scheduling arithmetic uses BigInt. Only the diagram scales to floating-point pixels. Subpixel spans can disappear, so use the interval ledger for exact values.

## How much more memory would make it fit?

Choose **One byte over**. Because allocations round up, a single byte past the page boundary forces another 2 MiB page. Slotproof reports the smallest increase in physical capacity and the earliest slot it unlocks. Existing reservations and the page size stay fixed.

When the window is exhausted, every legal start has a positive maximum deficit over its requested duration. We minimize that maximum. Moving a start left to the beginning of its current constant-load interval adds only load values already present and can remove later peaks. It therefore suffices to check interval starts. A decreasing queue tracks the maximum while each interval enters and leaves at most once, giving O(n) additional time and space. Ties keep the earliest start.

The six-second oracle enumerates all legal starts to check the minimum and tie rule. Separate cases test a one-byte reduction below the required increase and a 30-digit horizon. An independent test searches capacities by binary search on 600 seeded ledgers with 30-digit timestamps. It recounts jobs at each boundary and merges the forbidden start ranges, bypassing the planner’s queue. Whenever an increase is needed, it reruns the planner with that increase and again with one byte less. A 10,000-job case checks that a series of one-second gaps cannot accommodate a two-second request.

## Verification and boundaries

`node grammar.mjs` compares both acceptance and the entire parsed representation against a character-by-character reader with independent unit conversion and page rounding. It exercises all ASCII insertions and replacements in a sample, deletions, Unicode lookalikes, record order and limits on IDs, digits, input length and job count. The reader checks syntax and record constraints. Existing overloads are checked later by the planner. This is differential testing over 14,509 inputs.

The browser stage checks Chromium at widths of 320, 390 and 1,340 pixels. It locates controls by accessible name, uses Tab and Enter, checks status regions, verifies that the chart paints multiple colors, and checks for stale results, horizontal overflow and page errors. Screen-reader behavior, other browser engines and full accessibility conformance remain untested.

The test file loads the embedded engine directly. An independent oracle enumerates all 729 six-second traces over three loads, all six durations and four job sizes. For all 17,496 cases it compares earliest placement with a per-second scan and checks the complete rejected prefix, overlap witnesses and deficits. Other tests cover touching endpoints, rounding, input order, a huge horizon, invalid tokens, out-of-window overload and the 10,000-job cutoff. The inspector also checks all 61,236 legal starts in this grid against the independent per-second loads, including tied peaks, active-job totals and the first conflict. The oracle is exhaustive only over that finite grid.

A second oracle checks 5,000 seeded ledgers with overlapping jobs, nonzero start times and partial last pages. It scans each possible second and verifies that each rejection certificate covers exactly the rejected starts. Boundary tests include a 524,288-character input, a 32-character job ID, all five binary memory units, and a later overload after an early feasible gap.

For horizons near 10^30 seconds, a separate checker recomputes loads at job boundaries without using the scheduler’s event deltas. Tests deliberately corrupt a certificate to check for gaps, incorrect deficits, missing overlaps and an unsafe winner. A stress case checks 10,000 individual rejections before the first success.

Slotproof models one device with fungible pages, fixed sizes and no preemption. It does not predict allocator fragmentation, bandwidth, runtime variation, real GPU state or compute concurrency. The Chromium tests also download actual certificates, run the standalone checker and confirm that adding one byte causes rejection.

## Optional Lean verification

The JavaScript suite runs independently with the command above. With Lean 4.19.0 installed, run `lean Slotproof.lean` to check 36 theorems using the standard library.

- `conflict` constructs the overlapping second for each skipped start.
- `skip` proves that every integer start in a clipped certificate row fails when the stated interval is overloaded by the request.
- `earliest` proves minimality given a fitting candidate and a fully rejected prefix.
- `covered` joins any number of contiguous certificate rows by induction. Each row has to advance the cursor and identify a real blocking interval.
- `certifiedStart` applies the chain to a legal fitting start and proves that no earlier start works.
- `exhausted` rules out every legal start when the chain reaches one second past the latest start.
- `relax` proves that a feasible start stays feasible when capacity increases, occupancy drops, the rounded request shrinks or its duration shortens.
- `noDelay` applies that property to a checked rejection chain for the easier problem.

The minimum-capacity proofs add seven results.

- `needIff` proves that an increase covers the peak byte shortfall exactly when it makes the whole requested window feasible.
- `shiftLeft` proves that a feasible job can start at the beginning of its constant-load span.
- `pickSpec`, `betterTrans` and `scanSpec` prove that a scan minimizes the cost and chooses the earliest start among ties.
- `minimumCapacity` combines these results. Given legal boundaries covering all allowed starts, no smaller increase works anywhere and no equally cheap start comes earlier.
- `discardDominated` justifies removing a lower or equal deficit when a later interval has entered the window. The queue proofs below extend this local result.

The verifier adds `oneByteCertificate`. Given a feasible claim, exclusion of earlier starts and failure everywhere at one byte less for a positive increase, it proves optimality and the earliest tie.

Four theorems connect the counter algorithm to this certificate. The assumption is a contiguous list of nonempty intervals with correct loads covering the requested window.

- `advanceSound` proves the update for one interval. Until a fit is found, every earlier start before the current free run is excluded, and that run is too short. A recorded fit survives later blockers.
- `sweepSound` preserves that invariant through the complete list.
- `scanRunsSpec` proves that the scan returns the earliest fit or that no legal start fits.
- `checkedOptimal` applies this result at the proposed capacity and, when the increase is positive, at one byte less. These scans supply the exclusion premises of `oneByteCertificate`.

The JavaScript tests compare every prefix of 256 eight-second load patterns across eight durations with direct enumeration, then compare split and merged representations at common boundaries.

The tests pair 1,200 seeded ledgers with these relaxations whenever the original job fits. They also split reservations at 19 different boundaries across 12 durations. Splitting preserves the answer and peak load even when the certificate has more rows. These checks adapt the idea of pairing executable properties with formal statements from [FVSpec](https://arxiv.org/abs/2606.01008).

### From reservations to decisions

- `flatBetween`, `emitCovers` and `intervalsCover` prove that sorting reservation endpoints and emitting positive-length intervals gives exact occupancy throughout the window. Repeated endpoints and reservations crossing the window are allowed. `ledgerOptimal` supplies this coverage directly to `checkedOptimal`.
- `emptyQueue`, `expirePrefix`, `trimSuffix`, `expireQueue`, `pushQueue` and `queueMaximum` cover a queue of signed deficits with strictly increasing end times. Every discarded live sample has a retained replacement lasting at least as long with at least its value. Expiring the prefix and trimming the tail on insertion preserve the invariant. The head therefore gives the maximum. A test observes the JavaScript queue at 35,721 windows and compares every retained entry against a backward scan over unequal span widths.
- `digitsWithinSpec` and `decimalSpec` characterize the decimal recognizer on lists of character codes. It accepts exactly a single zero or a nonzero ASCII digit followed by up to 29 ASCII digits.

### Connecting the proofs to the program

The planner and verifier share a parser. If both round a request incorrectly, agreement between them gives little protection. Two additional pairs of theorems address shared assumptions.

- `roundedLe` and `roundedBounds` establish that rounding up gives the smallest sufficient whole-page multiple for any positive page size. JavaScript tests check all 140 power-of-two page sizes expressible by the input grammar.
- `eventBalance` and `eventLoad` show that arrivals through a timestamp minus releases through it equal the sum of active reservations, including simultaneous releases and arrivals.

The bridge runs the actual JavaScript parser, event builder and verifier counter. Lean checks 29 rounding examples, 20 occupancy examples, two complete interval lists and 112 intermediate counter states. Each state is compared with a fresh Lean scan of its entire prefix. The occupancy examples include tied boundaries and a time shift of 10²⁹ seconds. The bridge passes only decimal integers into the generated examples and removes the temporary file after checking.

The general proofs cover mathematical definitions. The examples connect those definitions to selected program executions. The JavaScript parser, sort, event loop, queue indices, choice of live window and browser still rely on tests. No end-to-end proof of the JavaScript implementation is claimed.

## AI disclosure

OpenAI ChatGPT and Codex were used extensively to design the scheduling algorithm, implement the interface, draft this documentation, author and run tests, develop and check the Lean lemmas, and diagnose a test that compared raw input order instead of decisions. The same tools helped build the independent certificate checker, chain proofs, relaxation tests, minimum-capacity calculation, Lean optimality proofs, independent capacity oracle, start-time inspector, claim verifier, coverage audit, mutation audit and JavaScript-to-Lean checks, counter, interval, queue and decimal proofs, grammar comparisons, browser tests, local runner, certificate export and standalone checker. No earlier project source or private data was imported.
