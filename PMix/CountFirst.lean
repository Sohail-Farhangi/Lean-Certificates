module

public import PMix.PhaseNumber

/-! # The first representative of a possibly resonant count -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}

open Tower Period
open scoped ComplexConjugate Classical Matrix
variable {d : ℕ}


variable {r : Fin d → ℝ} {y : ℝ}


def listCodes (d : ℕ) : ℕ → Count d :=
  Classical.choose (exists_surjective_nat (Count d))

theorem codes_surj : Function.Surjective (listCodes d) :=
  Classical.choose_spec (exists_surjective_nat (Count d))

def first (r : Fin d → ℝ) (y : ℝ) : Count d :=
  if h : ∃ k, coord r (listCodes d k) = y then listCodes d (Nat.find h) else 0

theorem first_spec (h : ∃ c, coord r c = y) : coord r (first r y) = y := by
  obtain ⟨c,rfl⟩ := h
  obtain ⟨k,hk⟩ := codes_surj c
  have he : ∃ j, coord r (listCodes d j) = coord r c := ⟨k,by rw [hk]⟩
  rw [first,dite_eq_left he]
  exact Nat.find_spec he

theorem mfirst (r : Fin d → ℝ) : Measurable (first r) := by
  refine (measurable_const (a := (0 : Count d))).measurable_of_countable_ne
    ((countable_range (coord r)).mono ?_)
  intro y hy
  by_contra h
  apply hy
  have he : ¬∃ k, coord r (listCodes d k) = y := fun ⟨k,hk⟩ ↦ h ⟨_,hk⟩
  rw [first,dite_eq_right he]

end PMix.Twist
