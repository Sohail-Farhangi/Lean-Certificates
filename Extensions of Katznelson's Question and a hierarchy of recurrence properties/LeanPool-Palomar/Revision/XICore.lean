module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Algebra.Polynomial.Div

/-! Coordinatewise substitutions in multivariate polynomials over the rationals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial
abbrev R := Polynomial ℚ
abbrev M (I : Type) := MvPolynomial I ℚ
variable {I J : Type}
def atX (i : I) : R →ₐ[ℚ] M I := Polynomial.aeval (X i : M I)
def plug (f : R) : M I →ₐ[ℚ] M I := aeval (fun i : I => atX i f)

theorem plug_X (f : R) (i : I) : plug f (X i) = atX i f := aeval_X _ _

theorem on_atX {S : Type} [CommRing S] [Algebra ℚ S] (A : M I →ₐ[ℚ] S) (i : I) (f : R) :
    A (atX i f) = Polynomial.aeval (A (X i)) f := by
  have hh : A.comp (atX i) = Polynomial.aeval (A (X i)) := by
    ext
    simp [atX]
  exact DFunLike.congr_fun hh f

theorem plug_atX (f g : R) (i : I) : plug f (atX i g) = atX i (g.comp f) := by
  rw [on_atX,plug_X]
  simp [atX,Polynomial.aeval_comp]

theorem plug_comp (f g : R) (p : M I) :
    plug f (plug g p) = plug (g.comp f) p := by
  have he : ((plug f : M I →ₐ[ℚ] M I).comp (plug g)) = plug (g.comp f) := by
    ext; simp only [AlgHom.comp_apply,plug_X,plug_atX]
  exact DFunLike.congr_fun he p


end Katznelson.Substitutions
end
