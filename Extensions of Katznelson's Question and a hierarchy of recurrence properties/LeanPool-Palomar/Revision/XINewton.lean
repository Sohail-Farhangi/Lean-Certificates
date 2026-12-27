module
public import Revision.XIPermit

/-! A substitution with arbitrarily high ramification over the roots, constructed over the rationals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial
open Polynomial
variable {g : R}
theorem one_step (h : IsCoprime g (derivative g)) :
    ∃ f, Allowed g f ∧ g ^ 2 ∣ g.comp f ∧ g ∣ derivative f := by
  obtain ⟨a,b,hab⟩ := h
  let f : R := Polynomial.X - g * b
  have hf : Allowed g f := by simp [Allowed,f]
  have hd : g ∣ derivative f := by
    refine ⟨a - derivative b,?_⟩
    simp only [f,map_sub,derivative_X,derivative_mul]
    linear_combination -hab
  obtain ⟨r,hr⟩ := hf.into
  have hD : g ∣ derivative (g.comp f) := by
    rw [derivative_comp]
    exact dvd_mul_of_dvd_left hd _
  rw [hr,derivative_mul] at hD
  have ht := (dvd_add_left (dvd_mul_right g (derivative r))).mp hD
  have hdv : g ∣ r := by
    have hmul := dvd_add (dvd_mul_right g (a*r)) (dvd_mul_of_dvd_right ht b)
    convert hmul using 1
    linear_combination -r * hab
  refine ⟨f,hf,?_,hd⟩
  rw [hr,pow_two]
  exact mul_dvd_mul_left _ hdv

theorem iterate_step (h : IsCoprime g (derivative g)) (n : ℕ) :
    ∃ f, Allowed g f ∧ g ^ (n+1) ∣ g.comp f ∧ g ^ n ∣ derivative f := by
  obtain ⟨u,hu,hg,hd⟩ := one_step h
  induction n with
  | zero => exact ⟨Polynomial.X,.base _,by simp⟩
  | succ n ih =>
    obtain ⟨f,hf,h1,h2⟩ := ih
    refine ⟨u.comp f,hu.comp hf,?_,?_⟩
    · rw [← Polynomial.comp_assoc,comp_eq_aeval]
      refine dvd_trans ?_ (map_dvd _ hg)
      rw [map_pow,← comp_eq_aeval]
      exact (pow_dvd_pow g (by show n+1+1 ≤ (n+1)*2; omega)).trans
        (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h1 _)
    · rw [derivative_comp,comp_eq_aeval]
      refine dvd_mul_of_dvd_right (h1.trans ?_) _
      rw [comp_eq_aeval]
      exact map_dvd _ hd


end Katznelson.Substitutions
end
