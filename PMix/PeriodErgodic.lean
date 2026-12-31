module

public import PMix.PeriodMeasurable
public import Mathlib.Dynamics.Ergodic.Function

/-! # Ergodicity turns countable heights into countable displacement vectors -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory Filter
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


/-- Ergodicity for the simultaneous vertical flow, not for each time separately. -/
def VErgodic (ν : Measure C.Pair) : Prop :=
  ∀ s : Set C.Pair, NullMeasurableSet s ν →
    (∀ t, Prod.map (C.V.move t) (C.V.move t) ⁻¹' s =ᵐ[ν] s) →
    (∀ᵐ p ∂ν, p ∈ s) ∨ (∀ᵐ p ∂ν, p ∉ s)

variable {ν : Measure C.Pair} {D : Set ℝ}

theorem correction_constant (he : C.VErgodic ν) (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.dy p ∈ D) :
    ∃ c, ∀ᵐ p ∂ν, C.correction p = c := by
  have hm := (C.correction_meas hD hd).nullMeasurable
  change ∃ c, C.correction =ᵐ[ν] Function.const C.Pair c
  refine exists_eventuallyEq_const_of_forall_separating
    MeasurableSet (fun U hU ↦ he _ (hm hU) ?_)
  intro t
  exact Eventually.of_forall fun p ↦ propext (by
    simp only [Set.mem_preimage,C.correct])

theorem displacement_set (he : C.VErgodic ν) (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.dy p ∈ D) :
    ∃ S : Set (ℝ × ℝ), S.Countable ∧ ∀ᵐ p ∂ν, C.read p.2 - C.read p.1 ∈ S := by
  obtain ⟨c,hc⟩ := C.correction_constant he hD hd
  refine ⟨_,hD.image (fun y ↦ (c + Period.potential B.r B.v y,y)),?_⟩
  filter_upwards [hd,hc] with p hp h
  exact ⟨C.dy p,hp,Prod.ext (sub_eq_iff_eq_add.mp h).symm rfl⟩

end Rows
end Board
end PMix.Sectors
