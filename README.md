# Slotproof

**Find the earliest time a job fits in GPU memory, and show why every earlier start fails.**

A shared GPU can have enough free memory right now and still run out halfway through your job. Slotproof checks the entire run against a list of planned reservations. If the job never fits, it calculates the smallest memory increase that would make it fit and the earliest start that increase unlocks.

Use it to plan an evaluation alongside a resident model, check a proposed handoff between jobs, or give a teammate a schedule they can verify independently. Everything runs locally in one HTML file. You supply the times and memory sizes. Slotproof never connects to a GPU or launches a job.

**[Download the project](https://github.com/bjw-0/slotproof/archive/refs/heads/main.zip)** · [Input format](#input-contract) · [Verify a result](#verify-a-result) · [Algorithms and proofs](VERIFICATION.md)

[Technical report (PDF, draft)](Slotproof-Technical-Report.pdf) · Five pages covering the scheduling algorithm, worked examples, certificate checks and proof limits.

## Try it in a minute

Extract the ZIP and open [index.html](index.html) in a modern browser. The **Busy GPU** example runs immediately. No installation, server or account is required.

A model occupies 10 GiB on a 24 GiB GPU. Your evaluation needs another 7 GiB for 30 uninterrupted seconds. A prefill job ends at second 25. Can you start then?

![Busy GPU example showing the reservation ledger on the left and the earliest available slot from second 60 to 90 on the right.](busy-gpu.png)

**Wait until second 60.** At second 25 there is plenty of free memory, but the gap lasts just 17 seconds. At second 42 the scheduled eval job adds 8 GiB. Running all three would require 10 + 8 + 7 = 25 GiB. Once eval ends at 60, the new job can finish at 90, five seconds before draft begins.

| Try this in the app | What you can check |
| --- | --- |
| Enter **25** under **Try a start time in seconds** and press **Inspect** | See the first conflict at 42, the 1 GiB shortfall and both active reservations. |
| Open **Challenge the answer**, change the start to **61** and press **Verify claim** | The job fits, but the verifier rejects the claim because 60 works earlier. |
| Choose **Exact handoff** | A job can start at 10 when the previous job releases memory, and finish exactly at 20 when the next begins. |
| Choose **One byte over** | A cache exceeds 4 GiB by one byte. Rounding to 2 MiB pages means the GPU needs another 2,097,152 bytes. |

## Plan your own job

Replace the text in **Reservation ledger** and press **Check schedule**. This is the complete Busy GPU example.

```text
gpu 24GiB 2MiB
job model 0 120 10GiB
job prefill 0 25 9GiB
job eval 42 60 8GiB
job draft 95 115 9GiB
ask 0 120 30 7GiB
```

The first line sets capacity and page size. Each `job` reserves memory from its start up to, but excluding, its end. The last line asks for 30 seconds anywhere between 0 and 120, using 7 GiB. Change 30 to **36** and run it again. The longest usable gap is only 35 seconds. The app now reports that adding 1 GiB would allow a start at second 25.

## Verify a result

Choose **Download certificate** to save the ledger, decision and exact memory intervals. The file includes job names and comments. Review it before sharing.

With Node.js 22 or 24, place [verify.mjs](verify.mjs) beside the downloaded file and run

```sh
node verify.mjs slotproof.json
```

The checker reads the ledger independently, reconstructs every interval and checks the earliest start. If the result requires extra memory, it also checks that one byte less fails everywhere. It needs neither the app nor an npm install.

To check that a certificate answers your original request, run `node verify.mjs slotproof.json original.txt`. Without that second file, a valid certificate for a different ledger could pass. The checker verifies the calculation. It cannot identify the author.

## What the answer covers

Slotproof models one GPU with fixed reservations and whole pages of memory. It assumes the job runs without interruption. It cannot predict fragmentation, changing memory demand, compute contention or actual runtime. Use **Exact intervals and rounded bytes** for intervals too narrow to see on the chart.

## Input contract

- Use ASCII, one record per line. LF and CRLF work. Spaces and tabs separate fields. Blank lines and whole lines starting with # after trimming are ignored. No inline comments. Input is limited to 524,288 UTF-16 code units before normalization.
- First record is exactly one **gpu CAPACITY PAGE**. Page size in bytes is a positive power of two no larger than capacity. Each reservation independently rounds up to whole pages. A partial last page cannot hold an allocation.
- Up to 10,000 **job ID START END SIZE** records. Unique case-sensitive IDs start with an ASCII letter, followed by up to 31 ASCII letters, digits, underscores or hyphens. Start is strictly less than end.
- Exactly one **ask FROM UNTIL DURATION SIZE** after the header, in any order relative to jobs. Duration is positive and must fit the window. The latest possible finish is UNTIL. Time values are nonnegative whole seconds. Endpoints are half-open, so release and acquisition can share a timestamp.
- Integers are unsigned decimal, 1–30 digits, without leading zeroes except 0. Memory is a positive integer immediately followed by B, KiB, MiB, GiB or TiB. No fractions, GB, scientific notation or implicit units.
- A plan with an existing overload anywhere is invalid, even outside the requested window. A well-formed request larger than the GPU returns no feasible start. The exact byte shortfall measures excess over physical capacity after rounding.

## Reproduce the checks

Run `bash check.sh` from the extracted project on Linux x86-64. See the [setup requirements and individual commands](VERIFICATION.md#run-everything) first. For a quick offline check with Node alone, run `node --test test.mjs certificate.test.mjs`.

The [verification guide](VERIFICATION.md) explains the algorithm, independent checker, intentionally corrupted examples and [40 Lean theorems](Slotproof.lean). The proofs cover mathematical models. Tests connect those models to selected JavaScript executions.

To see the tests catch a mistake, run `node slotproof-reduce.mjs --demo`. It changes a tie rule in memory and shrinks the failing schedule from eight jobs to one. The original file stays untouched.

## Project

Code Olympics Winter Championship 2026 · Precision · Solo

## AI disclosure

OpenAI ChatGPT and Codex were used extensively to design the scheduling algorithm, implement the interface, draft this documentation, author and run tests, develop and check the Lean lemmas, and diagnose a test that compared raw input order instead of decisions. The same tools helped build the independent certificate checker, chain proofs, relaxation tests, minimum-capacity calculation, Lean optimality proofs, independent capacity oracle, start-time inspector, claim verifier, coverage audit, mutation audit and JavaScript-to-Lean checks, counter, interval, queue and decimal proofs, grammar comparisons, browser tests, local runner, certificate export, standalone checker, scan equivalence proofs and counterexample reducer. No earlier project source or private data was imported.
