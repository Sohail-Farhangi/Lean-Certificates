module
public import Revision.XIEvaluate
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! Naturality of the evaluated jets and the weighted integration-by-parts symbols. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]
def jetMap (h : A →+* B) (z : Jet A) : Jet B := (h z.1, h z.2.1,h z.2.2)

theorem jetMap_jets (h : A →+* B) (x : A) (p : Polynomial A) :
    jetMap h (jets x p) = jets (h x) (p.map h) := by
  simp [jetMap,jets,Polynomial.derivative_map]

variable [Algebra ℚ A] [Algebra ℚ B]
theorem map_evalQ (h : A →+* B) (q : R) (x : A) :
    h (Polynomial.aeval x q) = Polynomial.aeval (h x) q := by
  have e : h.toRatAlgHom.comp (Polynomial.aeval x) =
      (Polynomial.aeval (h x) : R →ₐ[ℚ] B) := by
    ext; simp
  exact DFunLike.congr_fun e q

theorem entry_map (h : A →+* B) (w : ℕ) (q : R) (s : Bool) (z : Jet A) :
    h (entry w q s z) = entry w q s (jetMap h z) := by
  cases s <;> simp [jetMap,entry,map_evalQ]

theorem jetMap_Q (h : A →+* B) (x : A) (q : R) :
    jetMap h (jets x (q.map (algebraMap ℚ A))) =
      jets (h x) (q.map (algebraMap ℚ B)) := by
  rw [jetMap_jets,Polynomial.map_map]
  rw [show h.comp (algebraMap ℚ A) = algebraMap ℚ B by ext; apply h.map_rat_algebraMap]


end Katznelson.Substitutions
end
