module

public import PCoeff.CavityTame
public import PCoeff.CavityVault

/-! # The admissible two-sided profiles have finite volume -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}


theorem Tame.cover (h : Tame p i x z) : (x,z) ∈ vault p i := by
  choose f hf using fun m ↦ choose_band (x m)
  choose g hg using fun m ↦ choose_band (z m)
  obtain ⟨n,hn,he⟩ := marked_level (fun m ↦ max (f m) (g m)) i
  let F : Labels k n := fun m ↦ ⟨f m,(le_max_left _ _).trans_lt (hn m)⟩
  let G : Labels k n := fun m ↦ ⟨g m,(le_max_right _ _).trans_lt (hn m)⟩
  have hi := (hf i).zero h.pin.1
  have hj := (hg i).zero h.pin.2.1
  refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨(F,G),?_,hi,hj,?_,?_,he⟩⟩
  · change (x,z) ∈ sector p i f g
    refine ⟨chest_in.mpr fun m ↦ (hg m).both (hf m) ?_,
      chest_in.mpr fun m ↦ (hf m).both (hg m) ?_,?_,?_⟩
    · rw [mul_comm]
      exact (h.each m).imp And.symm (fun h ↦ h.2.1)
    · exact (h.each m).imp id (fun h ↦ h.2.1)
    · simpa [radius,hi,hj] using h.pin.2.2
    intro m hm
    have hh := (h.each m).resolve_left fun h' ↦ hm.ne' ((hf m).zero h'.1)
    exact ⟨(hf m).test hh.2.2.1 hm,(hf m).test hh.2.2.2 hm⟩
  · intro m hm
    exact (hf m).disjoint (hg m)
      ((h.each m).resolve_left fun h' ↦ hm.ne' ((hf m).zero h'.1)).2.1 hm
  intro m hm
  exact ((h.each m).resolve_left fun h' ↦ hm.ne' ((hg m).zero h'.2)).1

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
