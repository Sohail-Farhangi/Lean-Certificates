module

public import PCoeff.ShellSwap

/-! # Lifting an angular event to raw coordinate pairs -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shell
open Radial Sector MeasureTheory.Measure Module
open scoped Matrix Classical
variable {k : ℕ} {s t : ℝ} {x y : Space k}
  {G F : Set (Space k × Space k)} {P Q : Space k × Space k → ℝ}
  {L M : Space k →ₗ[ℝ] ℝ} {H : Space k →ₗ[ℝ] Space k}
  {U V X Y : Set (Space k)} {m : ℝ}


def lift (L M : Space k →ₗ[ℝ] ℝ) (H : Space k →ₗ[ℝ] Space k)
    (X Y : Set (Space k)) (G : Set (Space k × Space k)) :=
  {a : Space k × Space k | dir L a.1 ∈ X ∧ dir M a.2 ∈ Y ∧
    (dir L a.1,dir M a.2) ∈ G ∧ 0 < L a.1 ∧ 0 < M a.2 ∧ pairing H a.1 a.2 ≤ 1}

theorem lift_stable (hX : MeasurableSet X) (hY : MeasurableSet Y) (hg : MeasurableSet G) :
    Stable (lift L M H X Y G) := by
  constructor
  · have ha := (dir_meas L).comp (show Measurable (Prod.fst : Space k × Space k → Space k) from measurable_fst)
    have hb := (dir_meas M).comp (show Measurable (Prod.snd : Space k × Space k → Space k) from measurable_snd)
    have hc := L.continuous_of_finiteDimensional.measurable.comp (show Measurable (Prod.fst : Space k × Space k → Space k) from measurable_fst)
    have hd := M.continuous_of_finiteDimensional.measurable.comp (show Measurable (Prod.snd : Space k × Space k → Space k) from measurable_snd)
    exact (hX.preimage ha).inter ((hY.preimage hb).inter ((hg.preimage (ha.prodMk hb)).inter
      ((measurableSet_lt measurable_const hc).inter ((measurableSet_lt measurable_const hd).inter
        (measurableSet_le pairing_cont.measurable measurable_const)))))
  rintro t ht ⟨x,y⟩ ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [lift,mem_ofPred_eq,dilate_apply,dir_scale _ ht.ne',
    dir_scale _ (inv_pos.mpr ht).ne',map_smul,smul_eq_mul,pairing,smul_dotProduct,
    dotProduct_smul,mul_inv_cancel_left₀ ht.ne']
  exact ⟨h₁,h₂,h₃,mul_pos ht h₄,mul_pos (inv_pos.mpr ht) h₅,h₆⟩

end Shell
end PMix.Fixed
