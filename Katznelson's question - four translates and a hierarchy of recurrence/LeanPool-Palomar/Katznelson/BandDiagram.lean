module
public import Katznelson.BandLow

/-! Diagram role: one uniformly different low label and an independent common-band mask step. The graph has the required thinness bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {q : ℕ} [NeZero q] {G I : Type} [AddCommGroup G] [Fintype G]
  [Fintype I]

theorem complete_cost {s : I → G} {a : ℝ} (ha : 0 ≤ a) (hq : 2 ≤ q)
    (h : ∀ ψ, -a ≤ (eigen s ψ).re) (ψ : Dual (ZMod q × G)) :
    -(a+1/((q-1:ℕ):ℝ)) ≤ (eigen (combine s) ψ).re := by
  have : Nonempty (Other q) := other_ne hq
  let r := ψ.compAddMonoidHom (AddMonoidHom.inl _ _)
  let t := ψ.compAddMonoidHom (AddMonoidHom.inr _ _)
  rw [separate]
  change _ ≤ (eigen avoidZero r * eigen s t).re
  by_cases hr : r = 0
  · rw [hr,eigen_zero,one_mul]
    exact le_trans (neg_le_neg (le_add_of_nonneg_right (by positivity))) (h t)
  rw [others hr]
  have hn : ‖(-1:ℂ) / ((q-1:ℕ):ℂ) * eigen s t‖ ≤ 1 / ((q-1:ℕ):ℝ) := by
    rw [norm_mul,norm_div,norm_neg,norm_one,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (eigen_norm _ _)
  exact (neg_le_neg (hn.trans (le_add_of_nonneg_left ha))).trans
    (abs_le.mp (Complex.abs_re_le_norm _)).1

theorem low_ratio [Nonempty I] {B : ℕ} (hb : 0 < B) (hq : 2 ≤ q)
    {s : Fin B → I → G} (h : Fair s (1/(B:ℝ))) :
    Thin (edges (combine (q:=q) (mixed s)))
      (ENNReal.ofReal (2/(B:ℝ) + 1/((q-1:ℕ):ℝ))) := by
  have : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  have : Nonempty (Other q) := other_ne hq
  rw [show (2:ℝ)/B = 1/(B:ℝ)+1/B by ring]
  exact thin (by positivity) (complete_cost (by positivity) hq (mixed_real h hb (by positivity)))

end Katznelson.Channels
end
