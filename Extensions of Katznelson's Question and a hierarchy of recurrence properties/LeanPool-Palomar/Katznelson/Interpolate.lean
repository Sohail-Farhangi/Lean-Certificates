module
public import Katznelson.Complements
public import Katznelson.Intersect

/-! The interpolation example in Section 3, credit to Griesmer. Almost periodic means uniformly approximable by trigonometric polynomials. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


/-- Almost periodicity in the uniform trigonometric approximation
form; no equivalence with alternative definitions is required here. -/
def approximable (g : ℤ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ (α : Fin d → Torus) (w : Fin d → ℂ),
    ∀ x : ℤ, dist (g x) (∑ j, w j * ch x (α j)) < ε

def interpolation (E : Set ℤ) : Prop :=
  ∀ f : ℤ → ℂ, (∃ C : ℝ, ∀ x ∈ E, ‖f x‖ ≤ C) →
    ∃ g, Set.EqOn g f E ∧ approximable g

theorem near_period {g : ℤ → ℂ} (h : approximable g) {R : Set ℕ} (hr : Bohr R) :
    ∃ n ∈ R, 0 < n ∧ ∀ x : ℤ, dist (g (x+n)) (g x) < 1 := by
  obtain ⟨d,α,w,ha⟩ := h (1/3) (by norm_num)
  let F (y : Fin d → Torus) := ∑ j, w j * ch 1 (y j)
  have hc : Continuous F := by
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((ch_cont 1).comp (continuous_apply j))
  have hF (x : ℤ) : dist (g x) (F (x • α)) < 1/3 := by
    simpa only [F,Pi.smul_apply,ch,one_smul] using ha x
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (1/3) (by norm_num)
  have hh : Tests R d δ := by
    by_cases hz : d = 0
    · intro β
      obtain ⟨n,hn,hp⟩ := hr.exists_pos
      exact ⟨n,hn,hp,fun i => False.elim (by have := i.isLt; omega)⟩
    exact hr d (Nat.pos_of_ne_zero hz) δ hd
  obtain ⟨n,hn,hp,ht⟩ := hh α
  refine ⟨n,hn,hp,fun x => ?_⟩
  have hdist : dist ((x+n) • α) (x • α) < δ := by
    rw [dist_eq_norm,add_smul,add_sub_cancel_left,natCast_zsmul,pi_norm_lt_iff hd]
    exact ht
  have hm := hu hdist
  have h₁ := dist_triangle (g (x+n)) (F ((x+n) • α)) (g x)
  have h₂ := dist_triangle (F ((x+n) • α)) (F (x • α)) (g x)
  linarith [hF (x+n),show dist (F (x • α)) (g x) < 1/3 by rw [dist_comm]; exact hF x]


/-- Griesmer's interpolation example, for subsets of the integers,
as stated in the historical discussion of Section 3. -/
theorem interpolation_example {R : Set ℕ} {E : Set ℤ}
    (he : interpolation E) (hs : ∀ r ∈ R, (r : ℤ) ∈ Diff E) (hr : Bohr R) : TopRec R := by
  apply DiffRec.top
  apply ChromaticRec.diff
  rintro q ⟨c,hc⟩
  let f (x : ℤ) : ℂ := ((c x).val : ℂ)
  have hf : ∃ C : ℝ, ∀ x ∈ E, ‖f x‖ ≤ C := by
    refine ⟨q,fun x _ => ?_⟩
    rw [show f x = ((c x).val : ℂ) from rfl,Complex.norm_natCast]
    exact_mod_cast (c x).isLt.le
  obtain ⟨g,hg,ha⟩ := he f hf
  obtain ⟨n,hn,hp,hper⟩ := near_period ha hr
  obtain ⟨x,hx,hy⟩ := hs n hn
  have hd := hper x
  rw [hg hy,hg hx] at hd
  have hd' : dist ((c (x+n)).val : ℝ) ((c x).val : ℝ) < 1 := by
    unfold f at hd
    rw [dist_eq_norm,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real] at hd
    rwa [dist_eq_norm]
  rw [Real.dist_eq,abs_lt] at hd'
  exact hc n hn hp x (Fin.ext (by exact_mod_cast (show
      ((c (x+n)).val : ℤ) = ((c x).val : ℤ) by
        have h₁ : -(1 : ℤ) < (c (x+n)).val - ((c x).val : ℤ) := by exact_mod_cast hd'.1
        have h₂ : (c (x+n)).val - ((c x).val : ℤ) < 1 := by exact_mod_cast hd'.2
        omega)))

end Katznelson.Paper
end
