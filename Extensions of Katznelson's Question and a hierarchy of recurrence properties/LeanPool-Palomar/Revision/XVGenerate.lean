module
public import Revision.XVRoots
public import Mathlib.FieldTheory.Perfect

/-! A generator has positive degree unless every congruence polynomial is zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

variable {u : Filter ℤ} {g : R}
open Submodule.IsPrincipal
theorem has_generator (u : Filter ℤ) : ∃ g : R, ∀ q, Root u q ↔ g ∣ q :=
  ⟨generator (roots u), fun _ => mem_iff_generator_dvd (roots u)⟩

theorem positive [u.NeBot] (h : ∀ q, Root u q ↔ g ∣ q) (hg : g ≠ 0) :
    0 < g.natDegree := by
  by_contra! h'
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h')
  have hne : g.coeff 0 ≠ 0 := by
    intro h0
    exact hg (by rw [he,h0,map_zero])
  have hi : IsUnit g := Polynomial.isUnit_iff.mpr ⟨_,isUnit_iff_ne_zero.mpr hne,he.symm⟩
  exact proper ((h 1).mpr hi.dvd)

theorem coprime (h : Squarefree g) : IsCoprime g (Polynomial.derivative g) :=
  PerfectField.separable_iff_squarefree.mpr h


end Katznelson.Layers
end
