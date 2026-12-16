module
public import Katznelson.GridSpan
public import Katznelson.Slices
public import Katznelson.VisitsCircle

/-! Leave gaps between the dwell arcs for interpolation. Each dwell
is slightly longer than its requested share of grid points. -/
@[expose] public section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

variable {k : ℕ}

theorem lay_out (a : Fin k → ℝ) (h : ∀ i, 0 < a i) (hs : ∑ i, a i ≤ 1) :
    ∃ p : Fin k → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, p i + a i ≤ 1) ∧
      ∀ i j, i < j → p i + a i ≤ p j := by
  let p (i : Fin k) := ∑ t ∈ Iio i, a t
  have he (i : Fin k) : p i + a i = ∑ t ∈ insert i (Iio i), a t := by
    rw [sum_insert (by simp),add_comm]
  refine ⟨p,fun i => sum_nonneg (fun j _ => (h j).le),fun i => ?_,fun i j hij => ?_⟩
  · rw [he]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (h j).le)).trans hs
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => (h j).le)
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact mem_Iio.mpr hij
  exact mem_Iio.mpr ((mem_Iio.mp hu).trans hij)

theorem disjoint_arcs (p q : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, q i < 1)
    (hsep : ∀ i j, i < j → q i < p j) :
    Pairwise (Function.onFun Disjoint (fun i => arc (p i) (q i))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have ht {l : Fin k} {u : ℝ} (h : u ∈ Set.Icc (p l) (q l)) : u ∈ Set.Ico 0 (0+(1:ℝ)) :=
    ⟨(hp _).trans h.1,by simpa using h.2.trans_lt (hq _)⟩
  have hyx := (AddCircle.coe_eq_coe_iff_of_mem_Ico (ht hy) (ht hx)).mp he
  subst y
  rcases lt_or_gt_of_ne hij with h|h
  · exact (hsep _ _ h).not_ge (hy.1.trans hx.2)
  exact (hsep _ _ h).not_ge (hx.1.trans hy.2)

theorem dwell {δ γ : ℝ} (C : Cells δ k) (hγ : 0 < γ) (h₁ : γ < 1) :
    ∃ (ε : ℝ) (p : Fin k → ℝ), 0 < ε ∧
      Pairwise (Function.onFun Disjoint
        (fun i => arc (p i) (p i + γ*C.weight i + ε))) := by
  let ε := (1-γ)/(2*(k+1:ℝ))
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  let a (i : Fin k) := γ*C.weight i + 2*ε
  have ha (i : Fin k) : 0 < a i :=
    add_pos_of_nonneg_of_pos (mul_nonneg hγ.le measureReal_nonneg) (by positivity)
  have hs : ∑ i, a i ≤ 1 := by
    simp only [a,sum_add_distrib,← mul_sum,C.weights,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have heq : ε * (2*(k+1:ℝ)) = 1-γ := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨p,hp,hq,hsep⟩ := lay_out a ha hs
  refine ⟨ε,p,he,disjoint_arcs _ _ hp (fun i => ?_) (fun i j h => ?_)⟩
  · specialize hq i
    unfold a at hq
    linarith
  specialize hsep i j h
  unfold a at hsep
  linarith

end Katznelson.Spacer
end
