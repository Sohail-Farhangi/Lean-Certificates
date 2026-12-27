module
public import Revision.Reversal
public import Katznelson.Shifted

/-! Uniform central labels for any finite collection of integer ticks. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin
open CentralShift
open scoped Matrix.Norms.L2Operator


structure Source (θ : Torus) (N : ℕ) (δ : ℝ) where
  p : ℕ
  w : Twin (p+2) → Spin
  cont : Continuous w
  ok : ∀ a b : ℕ, a ≤ N → b ≤ N → ∀ g : Twin (p+2),
    dist (w (pivot (p+2)^b * (pivot (p+2)^a)⁻¹ * g))
      (rot (b • θ - a • θ) * w g) < δ

theorem source (θ : ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Source (θ:Torus) N δ) := by
  let η := δ/(2*N+1)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨p,hp,hl,_,_,w,hw,h⟩ := lemma17_1 θ he
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hh (a : ℕ) (x : Twin (p+2)) :
      dist (w (pivot (p+2)^a * x)) (rot (a • (θ:Torus)) * w x) ≤ a*η := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ',mul_assoc,succ_nsmul',rot_add,mul_assoc,Nat.cast_succ,add_mul,one_mul]
      apply (dist_triangle _ (rot (θ:Torus)*w (pivot (p+2)^a * x)) _).trans
      rw [spin_left,add_comm _ η]
      exact add_le_add (h _).le ih
  refine ⟨⟨p,w,hw,fun a b ha hb g => ?_⟩⟩
  let u := (pivot (p+2)^a)⁻¹ * g
  have hu : pivot (p+2)^a * u = g := mul_inv_cancel_left _ _
  rw [mul_assoc]
  apply lt_of_le_of_lt (dist_triangle _ (rot (b • (θ:Torus))*w u) _)
  have hi : rot (b • (θ:Torus))*w u =
      rot (b • (θ:Torus)-a • (θ:Torus)) * (rot (a • (θ:Torus))*w u) := by
    rw [← mul_assoc,← rot_add,sub_add_cancel]
  conv_lhs => rhs; lhs; rw [hi]
  rw [spin_left,dist_comm (rot _ * w u)]
  have hs := hh a u
  rw [hu] at hs
  apply lt_of_le_of_lt (add_le_add (hh b u) hs)
  rw [← add_mul]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right
    (show (b:ℝ)+a < 2*N+1 by exact_mod_cast (show b+a < 2*N+1 by omega)) he)
  exact mul_div_cancel₀ _ (by positivity)

theorem central_nat (p k : ℕ) (g : Twin (p+2)) :
    pivot (p+2)^k * g = g * pivot (p+2)^k :=
  (Commute.pow_left (show Commute (pivot (p+2)) g from pivot_central g) k).eq

end Katznelson.DualGraph
end
