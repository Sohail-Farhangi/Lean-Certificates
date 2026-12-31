module

public import PCoeff.LoomManifest

/-! # Adding one distinguished interval to a manifest -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}


theorem Manifest.extend (h : Manifest B o R) (ht : P.hi ∉ B) :
    Manifest (insert P.hi B) (fun b ↦ if b = P.hi then P.lo else o b) (insert P R) := by
  have hv : P ∉ R := fun hP ↦ ht (h.ends _ hP).1
  constructor
  · intro f
    rw [Finset.sum_insert ht,Finset.sum_insert hv,h.count,ite_eq_left rfl]
    congr 1
    exact Finset.sum_congr rfl fun b hb ↦ by
      rw [ite_eq_right (show b ≠ P.hi from fun he ↦ ht (he ▸ hb))]
  intro Q hQ
  rcases Finset.mem_insert.mp hQ with rfl|hq
  · exact ⟨Finset.mem_insert_self ..,ite_eq_left rfl⟩
  obtain ⟨hb,he⟩ := h.ends Q hq
  exact ⟨Finset.mem_insert_of_mem hb,by
    rw [ite_eq_right (show Q.hi ≠ P.hi from fun h ↦ ht (h ▸ hb)),he]⟩

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
