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

end Slotproof
