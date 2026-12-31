module

public import PCoeff.ShiftLive
public import PCoeff.ShiftDrift
public import PCoeff.FlowGeneric

/-! # A linear shift bound on the whole exit cone -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


def displacement (p : Rows (Fin k)) (l : List (Arrow (Fin k))) (f : Fin k → ℝ) :=
  (levelCost p f).comp (Matrix.toLin' (product ℝ l))

theorem disp_apply (p : Rows (Fin k)) (l : List (Arrow (Fin k))) (f x : Fin k → ℝ) :
    |displacement p l f x| = |p.jump (product ℝ l *ᵥ x) ⬝ᵥ f| := by
  change |height p (product ℝ l *ᵥ x) ⬝ᵥ f| = _
  rw [height_jump,neg_dotProduct,abs_neg]

theorem cone_bound (h : Walk p l r) (hp : p.Valid)
    (H : Wide r w x d) (hf : Rapid p r l f) (ha : Alive p l w f) :
    |displacement p l f x| ≤ tallyCost p f l w x := by
  let y := product ℝ l *ᵥ x
  have hw : Widths l y x := h.width_iff.mpr ⟨H.pos,rfl⟩
  have hn : 0 < ∑ i, y i := (hw.positive w).trans_le
    (Finset.single_le_sum (fun i _ ↦ (hw.positive i).le) (Finset.mem_univ _))
  let a := (∑ i, y i)⁻¹
  have hh : 0 < a := inv_pos.mpr hn
  have hy : Normalized (a • y) := by
    refine ⟨fun i ↦ mul_pos hh (hw.positive i),?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hn.ne'
  have hs : Widths l (a • y) (a • x) := by
    rw [h.width_iff,mulVec_smul]
    exact ⟨(H.scale hh).pos,rfl⟩
  have he := drift_le hp hy.1 (revive h hp hs (H.scale hh) hf ha)
  rw [linear_count h hp hs hy hf (H.scale hh),
    show a • y = product ℝ l *ᵥ (a • x) by rw [mulVec_smul],
    ← disp_apply,map_smul,smul_eq_mul,abs_mul,abs_of_pos hh] at he
  exact le_of_mul_le_mul_left he hh

end Traverse
end PMix.Fixed
