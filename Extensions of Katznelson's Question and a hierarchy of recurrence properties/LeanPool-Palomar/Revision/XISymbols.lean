module
public import Revision.XIJetMap
public import Revision.XIExtend

/-! Encode all permutation and derivative choices in a finite vector. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} [Fintype I] [Fintype E] {g : R} {w : I → ℕ} {q : E → I → R}

abbrev Rows (I : Type) := Equiv.Perm I × (I → Bool)

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

def symbols (w : I → ℕ) (q : E → I → R) (z : I → Jet A) (r : Rows I) : A :=
  ∑ e, ∏ i, entry (w (r.1 i)) (q e (r.1 i)) (r.2 i) (z i)

theorem symbols_map (h : A →+* B) (z : I → Jet A) (r : Rows I) :
    h (symbols w q z r) = symbols w q (fun i => jetMap h (z i)) r := by
  simp only [symbols,map_sum,map_prod,entry_map]

def atJets (w : I → ℕ) (q : E → I → R) (x : I → A) (p : Polynomial A) :
    Rows I → A := symbols w q (fun i => jets (x i) p)

theorem atJets_map (h : A →+* B) (x : I → A) (p : Polynomial A) (r : Rows I) :
    h (atJets w q x p r) = atJets w q (fun i => h (x i)) (p.map h) r := by
  simp only [atJets,symbols_map,jetMap_jets]


end Katznelson.Substitutions
end
