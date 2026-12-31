module

public import PMix.Contraction
public import PMix.CodeLimit

/-! # Cylinder diameters for induction words (§4.4) -/
@[expose] public section
noncomputable section
open Set Metric PMix.SectionMap
open scoped ENNReal
namespace PMix.Tree.Branches
variable {I : Type*} {k : ℕ} (S : Branches I (Fin k → ℝ))
  {A : I → Matrix (Fin k) (Fin k) ℝ} {c δ : ℝ}

structure UniformRows (A : I → Matrix (Fin k) (Fin k) ℝ) (c δ : ℝ) : Prop where
  pos : 0 < c
  lt : c < 1
  floor : 0 < δ
  simple : S.base ⊆ simplex k
  inside : ∀ x ∈ S.base, ∀ j, δ ≤ x j
  proj : ∀ a, S.branch a = project (A a)
  nonneg : ∀ a i j, 0 ≤ A a i j
  col : ∀ a j, 0 < ∑ i, A a i j
  ratio : ∀ a i j t, c * A a i t ≤ A a i j

variable {S}

theorem UniformRows.close (H : S.UniformRows A c δ) (w : List I) :
    ∀ x ∈ S.U w, ∀ y ∈ S.U w, Close x y ((1-c)^w.length * (δ⁻¹ * δ⁻¹)) := by
  induction w with
  | nil =>
    intro x hx y hy
    have hx' := S.U_subset _ hx
    have hy' := S.U_subset _ hy
    rw [List.length_nil,pow_zero,one_mul]
    exact close_of_floor (H.simple hx') (H.simple hy') H.floor
      (H.inside _ hx') (H.inside _ hy')
  | cons i w ih =>
    rw [S.U_cons,H.proj,List.length_cons,pow_succ',mul_assoc]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hy' := H.simple (S.U_subset _ hy)
    have hc := sub_pos.mpr H.lt
    have hd := H.floor
    exact (ih _ hx _ hy).project (by positivity) H.pos.le H.lt.le
      (H.simple (S.U_subset _ hx)) hy' (H.nonneg i) (H.col i)
      (overlap_of_row hy' (H.ratio i))

theorem UniformRows.diam (H : S.UniformRows A c δ) (w : List I) :
    ediam (S.U w) ≤ ENNReal.ofReal ((δ⁻¹ * δ⁻¹) *
      Real.exp (-(-Real.log (1-c)) * w.length)) := by
  have hc := sub_pos.mpr H.lt
  rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hc, mul_comm]
  apply ediam_le
  intro x hx y hy
  have hd := H.floor
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal ((H.close w _ hx _ hy).dist (by positivity)
    (H.simple (S.U_subset _ hx)) (H.simple (S.U_subset _ hy)))

end PMix.Tree.Branches
