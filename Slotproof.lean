import Std

/-!
Slotproof uses integer seconds and half-open intervals. This file checks
the mathematical certificate rule independently of the JavaScript parser,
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

end Slotproof
