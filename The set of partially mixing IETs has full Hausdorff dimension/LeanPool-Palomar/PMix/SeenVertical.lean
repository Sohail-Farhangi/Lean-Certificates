module

public import PMix.SeenInvariant

/-! # Vertical invariance in intrinsic coordinates, for both signs of time -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}

def intrinsic (u : U.states ω) (J : ProbabilityMeasure Graph) :=
  (J : Measure Graph).map (A.Frame u).decode

theorem conjugate (u : U.states ω) (s : ℝ) :
    (A.Frame u).V.together.move s ∘ (A.Frame u).decode =
      (A.Frame u).decode ∘ A.motion u s :=
  funext fun z ↦ ((A.Frame u).decode_snap
    ((A.Frame u).V.together.move s ((A.Frame u).decode z))).symm

theorem intrinsic_preserves (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J)) (s : ℝ) :
    MeasurePreserving ((A.Frame u).V.together.move s) (A.intrinsic u J) (A.intrinsic u J) := by
  let C := A.Frame u
  have h (t : ℝ) (ht : 0 ≤ t) :
      MeasurePreserving (C.V.together.move t) (A.intrinsic u J) (A.intrinsic u J) := by
    refine ⟨C.both_meas t,?_⟩
    unfold intrinsic
    rw [Measure.map_map (C.both_meas t) C.mdecode,A.conjugate,← Measure.map_map C.mdecode
      (A.motion_meas u t),(A.invariant ht hbig hb hj).map_eq]
  rcases le_total 0 s with hs|hs
  · exact h s hs
  have ht := h (-s) (neg_nonneg.mpr hs)
  refine ⟨C.both_meas s,?_⟩
  have he : C.V.together.move s ∘ C.V.together.move (-s) = id := by
    ext1 p
    rw [Function.comp_apply,← C.V.together.add,neg_add_cancel,C.V.together.zero]
    rfl
  conv_lhs => rw [← ht.map_eq,Measure.map_map (C.both_meas s) ht.measurable,he,Measure.map_id]

end Admitted
end PMix.Reversal.Atlas
