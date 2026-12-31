module

public import PCoeff.TwinPass
public import PCoeff.StrandVisit

/-! # Selecting the unique site from an initial primitive victory -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}

namespace Entrance
variable (hx : Entrance T x z)
include hx


theorem select_face (h : Walk T.row l q) (hi : Initial l w) (hn : l ≠ []) (he : Ends q w i) :
    ∃ β, ∃ B C, End (face β q) w B C ∧ 0 ≤ ∑ j, direct β (undo l z) j := by
  obtain ⟨A,ha⟩ := cases_ends he
  have hh := onset h T.standard.1 (source_base T.cut T.standard hx.tall).1 hn hi A
  have hm : ∃ β, (face β q).top = A ++ [w] ∧ 0 ≤ ∑ j, direct β (undo l z) j := by
    rcases ha with ht|ht
    · exact ⟨false,ht,hh.1 ht⟩
    refine ⟨true,ht,?_⟩
    simpa only [direct,↓reduceIte,Pi.neg_apply,Finset.sum_neg_distrib,neg_nonneg] using hh.2 ht
  obtain ⟨β,ht,hz⟩ := hm
  have hp := face_valid β (h.valid T.standard.1)
  obtain ⟨B,C,hb,_⟩ := List.eq_append_cons_of_mem (hp.2.2 w).2
  exact ⟨β,B,C,⟨hp,⟨A,ht⟩,hb⟩,hz⟩

end Entrance

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
