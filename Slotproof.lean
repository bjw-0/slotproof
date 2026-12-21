import Std

/-!
Slotproof uses integer seconds and half-open intervals. This file checks
the mathematical certificate and minimum-capacity rules independently of the JavaScript parser,
event construction and display. All memory quantities are rounded bytes.
Run with Lean 4.19.0 using `lean Slotproof.lean`.
-/

namespace Slotproof

def Fits (used : Nat → Nat) (cap size duration start : Nat) : Prop :=
  ∀ u, start ≤ u → u < start + duration → used u + size ≤ cap

-- Every start skipped by a blocking interval has a concrete conflicting second.
theorem conflict (cursor start t finish duration : Nat)
    (positive : 0 < duration) (nonempty : t < finish)
    (late : t < cursor + duration) (lo : cursor ≤ start) (hi : start < finish) :
    start ≤ max start t ∧ max start t < start + duration ∧
    t ≤ max start t ∧ max start t < finish := by
  omega

-- A printed row is clipped to the latest legal start, even when the
-- blocking interval continues past that start.
theorem skip (used : Nat → Nat) (cap size duration cursor t finish last start : Nat)
    (positive : 0 < duration) (nonempty : t < finish)
    (late : t < cursor + duration)
    (blocked : ∀ u, t ≤ u → u < finish → cap < used u + size)
    (lo : cursor ≤ start) (hi : start ≤ min (finish - 1) last) :
    start ≤ last ∧ ¬ Fits used cap size duration start := by
  have w := conflict cursor start t finish duration positive nonempty late lo (by omega)
  refine ⟨by omega, ?_⟩
  intro fits
  exact Nat.not_lt_of_ge (fits _ w.1 w.2.1) (blocked _ w.2.2.1 w.2.2.2)

-- If a fitting candidate has a rejected prefix, it is the earliest fit.
theorem earliest (used : Nat → Nat) (cap size duration first candidate : Nat)
    (valid : first ≤ candidate)
    (fits : Fits used cap size duration candidate)
    (excluded : ∀ s, first ≤ s → s < candidate → ¬ Fits used cap size duration s) :
    Fits used cap size duration candidate ∧ first ≤ candidate ∧
    ∀ s, first ≤ s → Fits used cap size duration s → candidate ≤ s := by
  refine ⟨fits, valid, ?_⟩
  intro s lo ok
  exact Nat.le_of_not_lt (fun before => excluded s lo before ok)

-- A chain covers [first, stop). Each row starts exactly where the
-- preceding one stopped. The exclusive end clips to last + 1.
inductive Chain (used : Nat → Nat) (cap size duration last : Nat) : Nat → Nat → Prop
  | empty (first : Nat) : Chain used cap size duration last first first
  | row {first cursor t finish : Nat}
      (prior : Chain used cap size duration last first cursor)
      (legal : cursor ≤ last) (advances : cursor < finish)
      (nonempty : t < finish) (late : t < cursor + duration)
      (blocked : ∀ u, t ≤ u → u < finish → cap < used u + size) :
      Chain used cap size duration last first (min (finish - 1) last + 1)

theorem covered {used : Nat → Nat} {cap size duration last first stop : Nat}
    (positive : 0 < duration) (chain : Chain used cap size duration last first stop) :
    first ≤ stop ∧ ∀ s, first ≤ s → s < stop → ¬ Fits used cap size duration s := by
  induction chain with
  | empty => exact ⟨Nat.le_refl _, by intros; omega⟩
  | @row cursor t finish prior legal advances nonempty late blocked ih =>
    obtain ⟨ordered, rejected⟩ := ih
    refine ⟨by omega, ?_⟩
    intro s lo hi
    by_cases h : s < cursor
    · exact rejected s lo h
    · exact (skip used cap size duration cursor t finish last s positive nonempty
        late blocked (by omega) (by omega)).2

theorem certifiedStart {used : Nat → Nat} {cap size duration last first candidate : Nat}
    (positive : 0 < duration) (chain : Chain used cap size duration last first candidate)
    (legal : candidate ≤ last) (fits : Fits used cap size duration candidate) :
    first ≤ candidate ∧ candidate ≤ last ∧ Fits used cap size duration candidate ∧
    ∀ s, first ≤ s → Fits used cap size duration s → candidate ≤ s := by
  obtain ⟨ordered, rejected⟩ := covered positive chain
  exact ⟨ordered, legal, fits,
    (earliest used cap size duration first candidate ordered fits rejected).2.2⟩

theorem exhausted {used : Nat → Nat} {cap size duration last first : Nat}
    (positive : 0 < duration) (chain : Chain used cap size duration last first (last + 1)) :
    ∀ s, first ≤ s → s ≤ last → ¬ Fits used cap size duration s := by
  intro s lo hi
  exact (covered positive chain).2 s lo (by omega)

-- The same start remains feasible when the load or request shrinks,
-- the duration shortens, or the device expands.
theorem relax {u v : Nat → Nat} {cap cap' size size' dur dur' s : Nat}
    (lighter : ∀ t, v t ≤ u t) (room : cap ≤ cap')
    (smaller : size' ≤ size) (shorter : dur' ≤ dur)
    (fits : Fits u cap size dur s) : Fits v cap' size' dur' s := by
  intro t lo hi
  have old := fits t lo (by omega)
  have load := lighter t
  omega

-- Given a checked rejection chain for the relaxed instance, its first
-- feasible start cannot be later than a known fit of the original.
theorem noDelay {u v : Nat → Nat} {cap cap' size size' dur dur' first last old new : Nat}
    (lighter : ∀ t, v t ≤ u t) (room : cap ≤ cap')
    (smaller : size' ≤ size) (shorter : dur' ≤ dur) (pos : 0 < dur')
    (orig : Fits u cap size dur old) (lo : first ≤ old)
    (chain : Chain v cap' size' dur' last first new) : new ≤ old := by
  have ok := relax lighter room smaller shorter orig
  exact Nat.le_of_not_lt fun earlier => (covered pos chain).2 old lo earlier ok

-- Peak shortfall over a half-open window, in bytes. Nat subtraction
-- clips excess capacity to zero.
def need (used : Nat → Nat) (cap size start : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => max (need used cap size start d) (used (start + d) + size - cap)

theorem needIff (used : Nat → Nat) (cap size start d extra : Nat) :
    need used cap size start d ≤ extra ↔ Fits used (cap + extra) size d start := by
  induction d with
  | zero =>
    simp only [need, Fits]
    constructor
    · intro _ t lo hi
      omega
    · intro _
      omega
  | succ d ih =>
    rw [need, Nat.max_le, ih]
    constructor
    · rintro ⟨prior, final⟩ t lo hi
      by_cases h : t < start + d
      · exact prior t lo h
      · have eq : t = start + d := by omega
        subst t
        omega
    · intro fits
      have final := fits (start+d) (by omega) (by omega)
      exact ⟨fun t lo hi => fits t lo (by omega), by omega⟩

-- Shifting a feasible start back to its span boundary preserves feasibility.
theorem shiftLeft {used : Nat → Nat} {cap size d a s : Nat}
    (le : a ≤ s) (flat : ∀ t, a ≤ t → t ≤ s → used t = used s)
    (fits : Fits used cap size d s) : Fits used cap size d a := by
  intro t lo hi
  by_cases h : t < s
  · rw [flat t lo (by omega)]
    exact fits s (by omega) (by omega)
  · exact fits t (by omega) (by omega)

-- Choose the smaller cost, breaking ties by the smaller start.
def Better (cost : Nat → Nat) (a b : Nat) : Prop :=
  cost a ≤ cost b ∧ (cost a = cost b → a ≤ b)

def pick (cost : Nat → Nat) (a b : Nat) : Nat :=
  if cost a < cost b ∨ (cost a = cost b ∧ a ≤ b) then a else b

theorem pickSpec (cost : Nat → Nat) (a b : Nat) :
    (pick cost a b = a ∨ pick cost a b = b) ∧
    Better cost (pick cost a b) a ∧ Better cost (pick cost a b) b := by
  unfold pick Better
  split <;> omega

theorem betterTrans {cost : Nat → Nat} {a b c : Nat}
    (ab : Better cost a b) (bc : Better cost b c) : Better cost a c := by
  unfold Better at *
  omega

theorem scanSpec (cost : Nat → Nat) (xs : List Nat) (a : Nat) :
    xs.foldl (pick cost) a ∈ a :: xs ∧
    ∀ s ∈ a :: xs, Better cost (xs.foldl (pick cost) a) s := by
  induction xs generalizing a with
  | nil => simp [Better]
  | cons b xs ih =>
    rw [List.foldl_cons]
    obtain ⟨mem, best⟩ := ih (pick cost a b)
    obtain ⟨which, ha, hb⟩ := pickSpec cost a b
    have step := best _ List.mem_cons_self
    simp only [List.mem_cons] at mem ⊢
    constructor
    · rcases mem with eq | rest
      · rw [eq]
        exact which.imp_right Or.inl
      · exact Or.inr (Or.inr rest)
    · intro s hs
      rcases hs with rfl | rfl | rest
      · exact betterTrans step ha
      · exact betterTrans step hb
      · exact best s (List.mem_cons_of_mem _ rest)

-- Every legal second belongs to a constant-load span with a listed start.
-- Given those boundaries, scanning their costs solves the full problem.
theorem minimumCapacity (used : Nat → Nat) (cap size d first last : Nat)
    (xs : List Nat)
    (legal : ∀ a ∈ first :: xs, first ≤ a ∧ a ≤ last)
    (cover : ∀ s, first ≤ s → s ≤ last →
      ∃ a ∈ first :: xs, a ≤ s ∧ ∀ t, a ≤ t → t ≤ s → used t = used s) :
    let cost := fun s => need used cap size s d
    let win := xs.foldl (pick cost) first
    first ≤ win ∧ win ≤ last ∧ Fits used (cap + cost win) size d win ∧
    ∀ s extra, first ≤ s → s ≤ last → Fits used (cap + extra) size d s →
      cost win ≤ extra ∧ (cost win = extra → win ≤ s) := by
  intro cost win
  obtain ⟨mem, best⟩ := scanSpec cost xs first
  obtain ⟨lo, hi⟩ := legal win mem
  refine ⟨lo, hi, (needIff used cap size win d _).mp (Nat.le_refl _), ?_⟩
  intro s extra lower upper fits
  obtain ⟨a, member, le, flat⟩ := cover s lower upper
  have bound : cost a ≤ extra :=
    (needIff used cap size a d extra).mpr (shiftLeft le flat fits)
  have h : Better cost win a := best a member
  unfold Better at h
  omega

-- A later span already reached by the right edge remains in every
-- subsequent window that still intersects the earlier span. If its
-- deficit is at least as large, removing the earlier one is safe.
theorem discardDominated (a b c e left next d old newer : Nat)
    (_earlier : a < b) (ordered : b ≤ c) (later : c < e)
    (entered : c < left + d) (forward : left ≤ next)
    (dominates : old ≤ newer)
    (stillLive : next < b ∧ a < next + d) :
    next < e ∧ c < next + d ∧ max old newer = newer := by
  omega

-- A feasible claim plus two exclusions certifies global optimality.
-- At zero extra capacity the cheaper-device obligation is vacuous.
theorem oneByteCertificate {used : Nat → Nat} {cap size d first last win extra : Nat}
    (legal : first ≤ win ∧ win ≤ last)
    (fits : Fits used (cap + extra) size d win)
    (noEarlier : ∀ s, first ≤ s → s < win → ¬ Fits used (cap + extra) size d s)
    (noCheaper : 0 < extra → ∀ s, first ≤ s → s ≤ last →
      ¬ Fits used (cap + extra - 1) size d s) :
    first ≤ win ∧ win ≤ last ∧ Fits used (cap + extra) size d win ∧
    ∀ s b, first ≤ s → s ≤ last → Fits used (cap + b) size d s →
      extra ≤ b ∧ (extra = b → win ≤ s) := by
  refine ⟨legal.1, legal.2, fits, ?_⟩
  intro s b lo hi feasible
  constructor
  · apply Nat.le_of_not_lt
    intro h
    apply noCheaper (by omega) s lo hi
    intro t before after
    have bound := feasible t before after
    omega
  · intro eq
    subst b
    exact Nat.le_of_not_lt (fun earlier => noEarlier s lo earlier feasible)

-- Both the planner and the verifier rely on per-job ceiling division.
def rounded (bytes page : Nat) : Nat := ((bytes + page - 1) / page) * page

theorem roundedLe (bytes page k : Nat) (pos : 0 < page) :
    rounded bytes page ≤ k * page ↔ bytes ≤ k * page := by
  unfold rounded
  rw [Nat.mul_le_mul_right_iff pos, Nat.div_le_iff_le_mul pos]
  omega

theorem roundedBounds (bytes page : Nat) (pos : 0 < page) :
    bytes ≤ rounded bytes page ∧ rounded bytes page < bytes + page := by
  have lo := (roundedLe bytes page ((bytes + page - 1) / page) pos).mp (Nat.le_refl _)
  have hi := (Nat.le_div_iff_mul_le pos).mp (Nat.le_refl ((bytes + page - 1) / page))
  unfold rounded
  omega

-- The aggregate of all arrivals through a second equals the aggregate
-- released through that second plus the direct half-open occupancy.
structure Reservation where
  start : Nat
  stop : Nat
  bytes : Nat
  valid : start < stop

def arrivalsAt (t : Nat) (j : Reservation) := if j.start ≤ t then j.bytes else 0
def releasesAt (t : Nat) (j : Reservation) := if j.stop ≤ t then j.bytes else 0
def activeAt (t : Nat) (j : Reservation) :=
  if j.start ≤ t ∧ t < j.stop then j.bytes else 0

theorem eventBalance (jobs : List Reservation) (t : Nat) :
    (jobs.map (arrivalsAt t)).sum =
      (jobs.map (releasesAt t)).sum + (jobs.map (activeAt t)).sum := by
  induction jobs with
  | nil => simp
  | cons j jobs ih =>
    have single : arrivalsAt t j = releasesAt t j + activeAt t j := by
      have valid := j.valid
      unfold arrivalsAt releasesAt activeAt
      split <;> split <;> split <;> omega
    simp only [List.map_cons, List.sum_cons]
    omega

theorem eventLoad (jobs : List Reservation) (t : Nat) :
    (jobs.map (arrivalsAt t)).sum - (jobs.map (releasesAt t)).sum =
      (jobs.map (activeAt t)).sum := by
  rw [eventBalance]
  omega

-- A span gives its exclusive end and the existing load since the prior end.
structure Span where
  stop : Nat
  load : Nat

def Covers (used : Nat → Nat) (limit : Nat) : Nat → List Span → Prop
  | atTime, [] => atTime = limit
  | atTime, x :: xs =>
    atTime < x.stop ∧ (∀ t, atTime ≤ t → t < x.stop → used t = x.load) ∧
    Covers used limit x.stop xs

structure Counter where
  run : Nat
  found : Option Nat
  deriving DecidableEq

def advance (cap size d : Nat) (c : Counter) (x : Span) : Counter :=
  if x.load + size > cap then ⟨x.stop, c.found⟩
  else if c.found = none ∧ d ≤ x.stop - c.run then ⟨c.run, some c.run⟩
  else c

def EarliestBy (used : Nat → Nat) (cap size d first edge win : Nat) : Prop :=
  first ≤ win ∧ win + d ≤ edge ∧ Fits used cap size d win ∧
  ∀ s, first ≤ s → s < win → ¬ Fits used cap size d s

-- Before success, every start before run is impossible. The remaining
-- suffix fits pointwise but is too short. After success the answer is fixed.
def Sound (used : Nat → Nat) (cap size d first edge : Nat) (c : Counter) : Prop :=
  match c.found with
  | some w => EarliestBy used cap size d first edge w
  | none => first ≤ c.run ∧ c.run ≤ edge ∧ edge < c.run + d ∧
    (∀ s, first ≤ s → s < c.run → ¬ Fits used cap size d s) ∧
    (∀ t, c.run ≤ t → t < edge → used t + size ≤ cap)

theorem advanceSound {used : Nat → Nat} {cap size d first edge : Nat}
    {c : Counter} {x : Span} (pos : 0 < d) (order : edge < x.stop)
    (flat : ∀ t, edge ≤ t → t < x.stop → used t = x.load)
    (inv : Sound used cap size d first edge c) :
    Sound used cap size d first x.stop (advance cap size d c x) := by
  rcases c with ⟨r, _ | w⟩
  · change first ≤ r ∧ r ≤ edge ∧ edge < r + d ∧ _ at inv
    obtain ⟨lo, hi, short, rejected, free⟩ := inv
    by_cases blocked : x.load + size > cap
    · simp only [advance, if_pos blocked, Sound]
      refine ⟨by omega, Nat.le_refl _, by omega, ?_, by intros; omega⟩
      intro s legal before fits
      by_cases old : s < r
      · exact rejected s legal old fits
      obtain ⟨a,b,f,g⟩ := conflict r s edge x.stop d pos order short (by omega) before
      have ok := fits _ a b
      rw [flat _ f g] at ok
      omega
    · have extended : ∀ t, r ≤ t → t < x.stop → used t + size ≤ cap := by
        intro t left right
        by_cases prior : t < edge
        · exact free t left prior
        rw [flat t (by omega) right]
        omega
      by_cases enough : d ≤ x.stop - r
      · simp only [advance, if_neg blocked, enough, and_self, if_true, Sound, EarliestBy]
        exact ⟨lo, by omega, fun t left right => extended t left (by omega), rejected⟩
      · simp only [advance, if_neg blocked, enough, and_false, if_false, Sound]
        exact ⟨lo, by omega, by omega, rejected, extended⟩
  · change EarliestBy used cap size d first edge w at inv
    obtain ⟨lo, hi, fit, earlier⟩ := inv
    have kept : EarliestBy used cap size d first x.stop w :=
      ⟨lo, by omega, fit, earlier⟩
    by_cases blocked : x.load + size > cap <;> simp [advance, blocked, Sound] <;> exact kept

theorem sweepSound {used : Nat → Nat} {cap size d first edge limit : Nat}
    {c : Counter} {xs : List Span} (pos : 0 < d)
    (trace : Covers used limit edge xs)
    (inv : Sound used cap size d first edge c) :
    Sound used cap size d first limit (xs.foldl (advance cap size d) c) := by
  induction xs generalizing edge c with
  | nil =>
    change edge = limit at trace
    subst edge
    exact inv
  | cons x xs ih =>
    rw [Covers] at trace
    exact ih trace.2.2 (advanceSound pos trace.1 trace.2.1 inv)

def scanRuns (cap size d first : Nat) (xs : List Span) : Option Nat :=
  (xs.foldl (advance cap size d) ⟨first, none⟩).found

theorem scanRunsSpec {used : Nat → Nat} {size d first limit : Nat}
    {xs : List Span} (cap : Nat) (pos : 0 < d)
    (trace : Covers used limit first xs) :
    match scanRuns cap size d first xs with
    | some w => EarliestBy used cap size d first limit w
    | none => ∀ s, first ≤ s → s + d ≤ limit → ¬ Fits used cap size d s := by
  have init : Sound used cap size d first first ⟨first, none⟩ :=
    by simp [Sound, pos]; constructor <;> intros <;> omega
  have inv := sweepSound pos trace init
  unfold scanRuns
  unfold Sound at inv
  split at inv
  · exact inv
  · obtain ⟨_, _, short, earlier, _⟩ := inv
    intro s lo hi
    exact earlier s lo (by omega)

-- The two scans now supply the exclusion premises of oneByteCertificate.
theorem checkedOptimal {used : Nat → Nat} {cap size d first limit win extra : Nat}
    {xs : List Span} (pos : 0 < d) (room : first + d ≤ limit)
    (trace : Covers used limit first xs)
    (found : scanRuns (cap + extra) size d first xs = some win)
    (cheaper : 0 < extra → scanRuns (cap + extra - 1) size d first xs = none) :
    first ≤ win ∧ win ≤ limit - d ∧ Fits used (cap + extra) size d win ∧
    ∀ s b, first ≤ s → s ≤ limit - d → Fits used (cap + b) size d s →
      extra ≤ b ∧ (extra = b → win ≤ s) := by
  have primary := scanRunsSpec (size := size) (cap + extra) pos trace
  rw [found] at primary
  change EarliestBy used (cap + extra) size d first limit win at primary
  obtain ⟨lo, hi, fits, earlier⟩ := primary
  refine oneByteCertificate ⟨lo, by omega⟩ fits earlier ?_
  intro positive s lower upper
  have secondary := scanRunsSpec (size := size) (cap + extra - 1) pos trace
  rw [cheaper positive] at secondary
  exact secondary s lower (by omega)

-- Interval construction from arbitrary input order, including repeated
-- endpoints, jobs crossing the window and jobs outside it.
def occupancy (jobs : List Reservation) (t : Nat) := (jobs.map (activeAt t)).sum
def endpoints (jobs : List Reservation) := jobs.flatMap fun j => [j.start, j.stop]

theorem flatBetween (jobs : List Reservation) (a t : Nat) (le : a ≤ t)
    (clear : ∀ x ∈ endpoints jobs, a < x → t < x) :
    occupancy jobs t = occupancy jobs a := by
  unfold occupancy
  congr 1
  apply List.map_congr_left
  intro j mem
  have start := clear j.start (List.mem_flatMap.mpr ⟨j, mem, by simp⟩)
  have stop := clear j.stop (List.mem_flatMap.mpr ⟨j, mem, by simp⟩)
  unfold activeAt
  split <;> split <;> omega

def spanLoad (jobs : List Reservation) (t : Nat) :=
  (jobs.map (arrivalsAt t)).sum - (jobs.map (releasesAt t)).sum

def emit (jobs : List Reservation) (limit : Nat) : Nat → List Nat → List Span
  | a, [] => if a < limit then [⟨limit, spanLoad jobs a⟩] else []
  | a, b :: bs =>
    if a < b ∧ b < limit then ⟨b, spanLoad jobs a⟩ :: emit jobs limit b bs
    else emit jobs limit a bs

theorem emitCovers (jobs : List Reservation) (limit a : Nat) (bs : List Nat)
    (le : a ≤ limit) (ordered : bs.Pairwise (· ≤ ·))
    (pending : ∀ x ∈ endpoints jobs, a < x → x < limit → x ∈ bs) :
    Covers (occupancy jobs) limit a (emit jobs limit a bs) := by
  induction bs generalizing a with
  | nil =>
    rw [emit]
    split
    · rename_i lt
      refine ⟨lt, ?_, rfl⟩
      intro t lo hi
      rw [spanLoad, eventLoad]
      apply flatBetween jobs a t lo
      intro x mem gt
      apply Nat.lt_of_not_ge
      intro hx
      change t < limit at hi
      exact List.not_mem_nil (pending x mem gt (by omega))
    · change a = limit
      omega
  | cons b bs ih =>
    obtain ⟨lower, tail⟩ := List.pairwise_cons.mp ordered
    rw [emit]
    split
    · rename_i good
      refine ⟨good.1, ?_, ih b (Nat.le_of_lt good.2) tail ?_⟩
      · intro t lo hi
        change t < b at hi
        rw [spanLoad, eventLoad]
        apply flatBetween jobs a t lo
        intro x mem gt
        by_cases h : x < limit
        · rcases List.mem_cons.mp (pending x mem gt h) with eq | rest
          · omega
          · have := lower x rest
            omega
        · omega
      · intro x mem gt lt
        exact (List.mem_cons.mp (pending x mem (by omega) lt)).resolve_left (by omega)
    · apply ih a le tail
      intro x mem gt lt
      exact (List.mem_cons.mp (pending x mem gt lt)).resolve_left (by omega)

def intervals (jobs : List Reservation) (a limit : Nat) :=
  emit jobs limit a ((endpoints jobs).mergeSort (fun x y => decide (x ≤ y)))

theorem intervalsCover (jobs : List Reservation) (a limit : Nat) (le : a ≤ limit) :
    Covers (occupancy jobs) limit a (intervals jobs a limit) := by
  apply emitCovers jobs limit a _ le
  · have sorted := List.sorted_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by simp; intros; omega) (by simp; intros; omega) (endpoints jobs)
    simpa using sorted
  · intro x mem _ _
    exact List.mem_mergeSort.mpr mem

theorem ledgerOptimal (jobs : List Reservation) {cap size d first limit win extra : Nat}
    (pos : 0 < d) (room : first + d ≤ limit)
    (found : scanRuns (cap + extra) size d first (intervals jobs first limit) = some win)
    (cheaper : 0 < extra → scanRuns (cap + extra - 1) size d first
      (intervals jobs first limit) = none) :
    first ≤ win ∧ win ≤ limit - d ∧ Fits (occupancy jobs) (cap + extra) size d win ∧
    ∀ s b, first ≤ s → s ≤ limit - d → Fits (occupancy jobs) (cap + b) size d s →
      extra ≤ b ∧ (extra = b → win ≤ s) :=
  checkedOptimal pos room (intervalsCover jobs first limit (by omega)) found cheaper

-- A discarded sample has a replacement that lasts at least as long
-- and is at least as large. This relation survives expiration.
structure Peak where
  stop : Nat
  value : Int

def Ahead (x y : Peak) := x.stop < y.stop ∧ y.value < x.value

structure QueueOK (live q : List Peak) : Prop where
  sorted : q.Pairwise Ahead
  subset : ∀ x ∈ q, x ∈ live
  dominates : ∀ x ∈ live, ∃ y ∈ q, x.stop ≤ y.stop ∧ x.value ≤ y.value

theorem emptyQueue : QueueOK [] [] := by
  constructor <;> simp

variable {live q : List Peak}

theorem expirePrefix (t : Nat) (ordered : q.Pairwise Ahead) :
    q.dropWhile (fun p => decide (p.stop ≤ t)) = q.filter (fun p => decide (t < p.stop)) := by
  induction q with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered
    by_cases h : x.stop ≤ t
    · simp [List.dropWhile, List.filter, h, Nat.not_lt.mpr h, ih rest]
    · have all : xs.filter (fun p => decide (t < p.stop)) = xs := by
        apply List.filter_eq_self.mpr
        intro y mem
        exact decide_eq_true (Nat.lt_trans (Nat.lt_of_not_ge h) (before y mem).1)
      simp [List.dropWhile, List.filter, h, Nat.lt_of_not_ge h, all]

theorem trimSuffix (v : Int) (ordered : q.Pairwise Ahead) :
    q.takeWhile (fun p => decide (v < p.value)) = q.filter (fun p => decide (v < p.value)) := by
  induction q with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered
    by_cases h : v < x.value
    · simp [List.takeWhile, List.filter, h, ih rest]
    · have none : xs.filter (fun p => decide (v < p.value)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y mem
        have := (before y mem).2
        simp; omega
      simp [List.takeWhile, List.filter, h, none]

theorem expireQueue (t : Nat) (ok : QueueOK live q) :
    QueueOK (live.filter fun p => decide (t < p.stop))
      (q.dropWhile fun p => decide (p.stop ≤ t)) := by
  rw [expirePrefix t ok.sorted]
  refine ⟨ok.sorted.filter _, ?_, ?_⟩
  · intro x mem
    obtain ⟨m, gt⟩ := List.mem_filter.mp mem
    exact List.mem_filter.mpr ⟨ok.subset x m, gt⟩
  · intro x mem
    obtain ⟨m, gt⟩ := List.mem_filter.mp mem
    obtain ⟨y, n, le, ge⟩ := ok.dominates x m
    exact ⟨y, List.mem_filter.mpr ⟨n, decide_eq_true
      (Nat.lt_of_lt_of_le (of_decide_eq_true gt) le)⟩, le, ge⟩

theorem pushQueue (p : Peak) (ok : QueueOK live q)
    (newest : ∀ x ∈ live, x.stop < p.stop) :
    QueueOK (live ++ [p]) ((q.takeWhile fun x => decide (p.value < x.value)) ++ [p]) := by
  rw [trimSuffix p.value ok.sorted]
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨ok.sorted.filter _, by simp, ?_⟩
    intro x m y n
    obtain ⟨mem, lt⟩ := List.mem_filter.mp m
    rw [List.mem_singleton.mp n]
    exact ⟨newest x (ok.subset x mem), of_decide_eq_true lt⟩
  · intro x m
    rcases List.mem_append.mp m with old | last
    · exact List.mem_append_left _ (ok.subset x (List.mem_filter.mp old).1)
    · exact List.mem_append_right _ last
  · intro x m
    rcases List.mem_append.mp m with old | last
    · obtain ⟨y, mem, le, ge⟩ := ok.dominates x old
      by_cases h : p.value < y.value
      · exact ⟨y, List.mem_append_left _ (List.mem_filter.mpr ⟨mem, decide_eq_true h⟩), le, ge⟩
      · exact ⟨p, by simp, Nat.le_of_lt (newest x old), by omega⟩
    · rw [List.mem_singleton.mp last]
      exact ⟨p, by simp, by omega, by omega⟩

theorem queueMaximum {a : Peak} (ok : QueueOK live (a :: q)) :
    a ∈ live ∧ ∀ x ∈ live, x.value ≤ a.value := by
  refine ⟨ok.subset a (by simp), ?_⟩
  intro x mem
  obtain ⟨y, m, _, ge⟩ := ok.dominates x mem
  rcases List.mem_cons.mp m with rfl | tail
  · exact ge
  · have := ((List.pairwise_cons.mp ok.sorted).1 y tail).2
    omega

-- Numeric ASCII code points. State counts digits already consumed.
def digitsWithin : Nat → List Nat → Bool
  | _, [] => true
  | n, c :: cs => decide (n < 30 ∧ 48 ≤ c ∧ c ≤ 57) && digitsWithin (n+1) cs

theorem digitsWithinSpec (n : Nat) (cs : List Nat) (room : n ≤ 30) :
    digitsWithin n cs = true ↔ n + cs.length ≤ 30 ∧ ∀ c ∈ cs, 48 ≤ c ∧ c ≤ 57 := by
  induction cs generalizing n with
  | nil => simp [digitsWithin, room]
  | cons c cs ih =>
    by_cases h : n < 30
    · simp only [digitsWithin, Bool.and_eq_true, decide_eq_true_eq, ih (n+1) (by omega),
        List.length_cons, List.forall_mem_cons]
      have eq : n + (cs.length + 1) = n + 1 + cs.length := by omega
      rw [eq]
      simp [h, and_assoc, and_left_comm, and_comm]
    · have tooLong : ¬ n + (cs.length + 1) ≤ 30 := by omega
      simp [digitsWithin, h, tooLong]

def decimal : List Nat → Bool
  | [] => false
  | c :: cs => (if c = 48 then cs.isEmpty else true) && digitsWithin 0 (c :: cs)

theorem decimalSpec (cs : List Nat) :
    decimal cs = true ↔ cs = [48] ∨
      (∃ c rest, cs = c :: rest ∧ 49 ≤ c ∧ c ≤ 57 ∧ rest.length ≤ 29 ∧
        ∀ d ∈ rest, 48 ≤ d ∧ d ≤ 57) := by
  cases cs with
  | nil => simp [decimal]
  | cons c rest =>
    by_cases h : c = 48
    · subst c
      cases rest <;> simp [decimal, digitsWithin]
    · simp [decimal, h, digitsWithinSpec]
      constructor
      · rintro ⟨len, ⟨lo, hi⟩, all⟩
        exact ⟨c, rest, by simp, by omega, hi, by omega, all⟩
      · rintro ⟨a, xs, eq, lo, hi, len, all⟩
        rcases eq with ⟨rfl,rfl⟩
        exact ⟨by omega, ⟨by omega, hi⟩, all⟩

-- The standalone checker postpones success until a blocker or the end.
-- Model its break by returning the candidate immediately at that blocker.
def gapScan (cap size d limit : Nat) : Nat → Nat → List Span → Option Nat
  | c, _, [] => if c + d ≤ limit then some c else none
  | c, a, x :: xs =>
    if x.load + size > cap then
      if c + d ≤ a then some c else gapScan cap size d limit x.stop x.stop xs
    else gapScan cap size d limit c x.stop xs

theorem recordedFit (cap size d c w : Nat) (xs : List Span) :
    (xs.foldl (advance cap size d) ⟨c, some w⟩).found = some w := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    by_cases blocked : x.load + size > cap <;> simp [advance, blocked, ih]

-- The candidate may already fit. The run counter would have recorded it,
-- whereas gapScan carries it forward over any additional free spans.
theorem gapInvariant {used : Nat → Nat} {limit a : Nat} {xs : List Span}
    (cap size d c : Nat) (pos : 0 < d) (trace : Covers used limit a xs) :
    gapScan cap size d limit c a xs =
      (xs.foldl (advance cap size d)
        ⟨c, if c + d ≤ a then some c else none⟩).found := by
  induction xs generalizing c a with
  | nil =>
    change a = limit at trace
    subst a
    rfl
  | cons x xs ih =>
    rw [Covers] at trace
    obtain ⟨lt, _, tail⟩ := trace
    rw [gapScan, List.foldl_cons]
    by_cases blocked : x.load + size > cap
    · by_cases done : c + d ≤ a
      · simp [blocked, done, advance, recordedFit]
      · have short : ¬ x.stop + d ≤ x.stop := by omega
        simpa [blocked, done, advance, short] using ih x.stop tail
    · by_cases done : c + d ≤ a
      · have kept : c + d ≤ x.stop := by omega
        simpa [blocked, done, advance, kept] using ih c tail
      · by_cases fits : c + d ≤ x.stop
        · have yes : d ≤ x.stop - c := by omega
          simpa [blocked, done, advance, fits, yes] using ih c tail
        · have no : ¬ d ≤ x.stop - c := by omega
          simpa [blocked, done, advance, fits, no] using ih c tail

theorem gapEqualsRuns {used : Nat → Nat} {first limit : Nat} {xs : List Span}
    (cap size d : Nat) (pos : 0 < d) (trace : Covers used limit first xs) :
    gapScan cap size d limit first first xs = scanRuns cap size d first xs := by
  have short : ¬ first + d ≤ first := by omega
  simpa [short, scanRuns] using gapInvariant cap size d first pos trace

theorem gapOptimal {used : Nat → Nat} {cap size d first limit win extra : Nat}
    {xs : List Span} (pos : 0 < d) (room : first + d ≤ limit)
    (trace : Covers used limit first xs)
    (found : gapScan (cap + extra) size d limit first first xs = some win)
    (cheaper : 0 < extra → gapScan (cap + extra - 1) size d limit first first xs = none) :
    first ≤ win ∧ win ≤ limit - d ∧ Fits used (cap + extra) size d win ∧
    ∀ s b, first ≤ s → s ≤ limit - d → Fits used (cap + b) size d s →
      extra ≤ b ∧ (extra = b → win ≤ s) := by
  rw [gapEqualsRuns _ _ _ pos trace] at found cheaper
  exact checkedOptimal pos room trace found cheaper

end Slotproof
