module
public import Revision.XISymbols
public import Revision.XIFormal
public import Revision.XIPermit
public import Revision.XIHermite

/-! Replace the free coefficients of a congruence-preserving substitution by rational parameters. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} [Fintype I] [Fintype E] {g : R} {w : I → ℕ} {q : E → I → R}

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem rational_jets (g : R) (x : I → A) (U : Submodule A (Rows I → A))
    (h : ∀ f : R, Allowed g f → atJets w q x (f.map (algebraMap ℚ A)) ∈ U)
    (b : Polynomial A) :
    atJets w q x (Polynomial.X + g.map (algebraMap ℚ A) * b) ∈ U := by
  classical
  let P := Polynomial.X + (g.map (algebraMap ℚ A)).map (MvPolynomial.C (σ := ℕ)) *
    formalPoly A b.support
  let t := atJets w q (fun i => (C (x i) : MvPolynomial ℕ A)) P
  have he (y : ℕ → A) : (fun r => MvPolynomial.eval y (t r)) =
      atJets w q x (Polynomial.X + g.map (algebraMap ℚ A) * freeCoeffs b.support y) := by
    have eq : (MvPolynomial.eval y).comp (C : A →+* MvPolynomial ℕ A) = RingHom.id A := by
      ext; simp
    funext r
    simp only [t,atJets_map,eval_C,P,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,
      formal_eval]
    rw [Polynomial.map_map,eq,Polynomial.map_id]
  have hs : ∀ y : ℕ → ℚ, (fun r =>
      MvPolynomial.eval (fun i => algebraMap ℚ A (y i)) (t r)) ∈ U := by
    intro y
    rw [he,← free_map,← Polynomial.map_mul,← Polynomial.map_X (algebraMap ℚ A),
      ← Polynomial.map_add]
    apply h
    simp [Allowed]
  have hbb := extend_inputs t U hs b.coeff
  rwa [he,free_id] at hbb


end Katznelson.Substitutions
end
