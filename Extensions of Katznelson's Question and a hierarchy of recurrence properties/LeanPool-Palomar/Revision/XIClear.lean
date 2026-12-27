module
public import Revision.XIProduct
public import Revision.XINewton

/-! The reduction to the open configuration stratum: clear any prescribed power of its denominator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [Fintype I]

theorem boundary_act (h : Regular g w m p) (k : ℕ)
    (hg : g ^ (k+1) ∣ g.comp f) (hd : g ^ k ∣ Polynomial.derivative f) (i : I) :
    atX i g ^ k ∣ act w f p := by
  rw [act_def]
  by_cases hw : w i = 0
  · apply dvd_mul_of_dvd_right
    refine dvd_trans ?_ (map_dvd (plug f) (h.boundary _ hw))
    rw [plug_atX,← map_pow]
    exact map_dvd _ ((pow_dvd_pow g (Nat.le_succ _)).trans hg)
  apply dvd_mul_of_dvd_left
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (mem_univ i))
  rw [← map_pow]
  exact (map_dvd _ hd).trans (dvd_pow_self _ hw)

theorem clear_all [Nonempty I] (hg : g ≠ 0) (hs : IsCoprime g (Polynomial.derivative g))
    (h : Regular g w m p) [DecidableEq I]
    (ih : ∀ i : I, Nonempty (Rest i) → Solves g (Rest i)) (k : ℕ) :
    ∃ u : Mix g, denom g I ^ k ∣ u.effect w p := by
  let r := k * Fintype.card (Sites I)
  obtain ⟨v,hv⟩ := raise_all hg h ih univ r
  obtain ⟨f,hf,hg',hd⟩ := iterate_step hs r
  refine ⟨(Mix.single f hf).after v,?_⟩
  rw [Mix.combine]
  apply large_product
  rintro (i | ⟨i,j⟩)
  · exact boundary_act (h.stable v) _ hg' hd i
  by_cases eq : i = j
  · simp [divisor, eq]
  rw [divisor,ite_eq_right eq]
  refine keep_factor _ _ ?_ (hv (i,j) (mem_univ _) eq)
  intro u _
  rw [map_pow]
  exact pow_dvd_pow_of_dvd (wall_preserve u _ _) _


end Katznelson.Substitutions
end
