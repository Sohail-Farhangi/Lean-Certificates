module

public import Sharp.Obstruction
public import Sharp.Parameters

/-! # The sharp upper bound for dominated constant kernels -/

@[expose] public section

noncomputable section
open Finset Matrix

namespace Sharp

variable {G : Type} [AddGroup G]

/-- A kernel whose Gram form dominates the constant kernel B. -/
structure Dominates (f : G → ℝ) (B : ℝ) : Prop where
  norm : f 0 = 1
  even : ∀ g, f (-g) = f g
  lower : ∀ {I : Type} [Fintype I] (v : I → G) (a : I → ℝ),
    B * (∑ i, a i)^2 ≤ ∑ i, ∑ j, a i * a j * f (v i - v j)

variable {f : G → ℝ} {B b s t : ℝ} {E : Set G}

def remainder (f : G → ℝ) (b : ℝ) (g : G) := (f g - b)/(1-b)

theorem Dominates.residual (h : Dominates f B) (hb : b ≤ B) (hb' : b < 1) :
    Covariance (remainder f b) := by
  have hp := sub_pos.mpr hb'
  refine ⟨by rw [remainder,h.norm,div_self hp.ne'],fun g => by rw [remainder,h.even]; rfl,?_⟩
  intro I fi v
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial,covMat_apply,covMat_apply,remainder,← neg_sub (v i) (v j),h.even]
    rfl
  intro a

  have he : star a ⬝ᵥ covMat (remainder f b) v *ᵥ a =
      ((∑ i, ∑ j, a i * a j * f (v i - v j)) - b * (∑ i, a i)^2) / (1-b) := by
    have hsq : b * (∑ i, a i)^2 = ∑ i, ∑ j, b * a i * a j := by
      rw [sq, ← mul_assoc]
      simp only [← mul_sum, ← sum_mul]
    rw [hsq]
    simp only [dotProduct, mulVec, Pi.star_apply,star_trivial, covMat_apply, mul_sum,
      ← sum_sub_distrib, sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold remainder
    ring
  rw [he]
  exact div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans
    (h.lower v a))) hp.le

theorem Dominates.obstruct [Countable G] (h : Dominates f B) (hz : ∀ r ∈ E, f r = 0)
    (hs : 2 < s) (hb : beta s ≤ B) {t : ℝ} (ht : t < s) : ¬ GroupNice E t := by
  have hc := h.residual hb (by linarith [beta_lt hs])
  have hr (r : G) (h' : r ∈ E) : remainder f (beta s) r = -alpha s := by
    rw [remainder,hz r h', zero_sub, neg_div,beta_compl hs]
  have hm : max t 2 < s := max_lt ht hs
  rw [← alpha_exp hs] at hm
  exact fun hn => obstruction_not_nice hc hr (alpha_lt hs) (by linarith [le_max_right t (2:ℝ)] : 0 ≤ max t 2) hm
    (hn.mono (Set.Subset.refl _) (le_max_left t 2))

/-- Any positive atom *larger* than the bound contains a strictly smaller mass b below 1/2.
Removing only b avoids a singular endpoint, even when the full atom has mass 1/2. -/
theorem Dominates.optimal [Countable G] (h : Dominates f B) (hz : ∀ r ∈ E, f r = 0)
    (hs : 2 < s) (hn : GroupNice E s) : B ≤ beta s := by
  by_contra! hbad
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hbad (beta_lt hs))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hb'
  have h1 : 0 < 1-b := by linarith
  have hc := h.residual hl.le (by linarith)
  have hr (r : G) (h' : r ∈ E) : remainder f b r = -(b/(1-b)) := by
    rw [remainder,hz r h', zero_sub, neg_div]
  have hlt : b/(1-b) < 1 := (div_lt_one h1).mpr (by linarith)
  have he : s < 2/(1-b/(1-b)) := by
    rw [lt_div_iff₀ (sub_pos.mpr hlt)]
    have h2 : 0 < s-1 := by linarith
    unfold beta at hb
    field_simp at hb ⊢
    linarith
  exact obstruction_not_nice hc hr hlt (by linarith) he hn

end Sharp
