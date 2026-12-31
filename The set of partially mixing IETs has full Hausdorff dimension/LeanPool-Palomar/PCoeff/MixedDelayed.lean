module

public import PCoeff.MixedFrame

/-! # Seed estimates for two-sided frequency cutoffs at a primitive row -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree
open scoped Matrix
namespace PMix.Window.Mixed

variable {k : ℕ} {ι : Type*} [Fintype ι] {P : Trials ι} {A : ι → Square k}
    {δ τ : ℝ} {h : Row k} {r : ℕ}

theorem Harness.primitive (Q : Harness P A δ) (hh : Direction δ h) (hp : Primitive h)
    (ht : 1 ≤ total h) (hb : total h + 1 ≤ Q.K)
    (ha : 0 ≤ τ) (hr : 1 ≤ τ * 2^r) :
    Q.Seed h (Set.Icc τ (1-τ)) r := by
  refine ⟨hh,?_,?_⟩
  · rintro t ⟨ht₁,ht₂⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha.trans ht₁)]
    have he := mul_le_of_le_one_left (norm_nonneg h) (by linarith : t ≤ 1)
    exact (add_le_add_left (he.trans (norm_total hh.nonneg)) 1).trans hb
  · rintro w hw t ⟨ht₁,ht₂⟩ z hz hc
    have hs := hh.image (Q.adm w)
    have hg := hp.after (Q.lattice w)
    have hl : 2^r ≤ total (h ᵥ* multiply A w) :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw).trans
        ((le_mul_of_one_le_right (by positivity) ht).trans (PMix.Lineage.geometric_growth Q.rich hh w))
    have he := hr.trans (mul_le_mul_of_nonneg_left hl ha)
    have hn := hg.nonparallel hs hz hc (by linarith only [Q.pull,Q.radius])
      (he.trans (mul_le_mul_of_nonneg_right ht₁ hs.pos.le))
      (he.trans (mul_le_mul_of_nonneg_right (by linarith only [ht₂]) hs.pos.le))
    have huv : total (h ᵥ* multiply A w) ≤ Q.K * Q.B^w.length := by
      rw [mul_comm Q.K]
      exact ((Q.stretch w).grows _ hh.nonneg).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hb]) (Q.stretch w).pos.le)
    apply le_trans (hg.1.cross_lower hz hn)
    rw [altitude,← mul_div_assoc,le_div_iff₀ hs.pos,mul_comm ‖_‖]
    exact mul_le_mul_of_nonneg_right huv (norm_nonneg _)

end PMix.Window.Mixed
