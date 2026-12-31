module

public import PCoeff.CordWrapped
public import PCoeff.PortsTop

/-! # Upper and nonterminal estimates for solitary orders -/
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

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}

open Defect.Riding Defect.Riding.Ports


open Defect PMix.Zip

theorem upperPlain (hs : Solitary p) (T : End p w B C) (hj : j ∈ C)
    (hh : a ∈ Barrier.upperSet p z w j C) :
    ∃ V, Plain p.top z (· < 0) j (a - L p z j) V w := by
  obtain ⟨_,hh|⟨_,hh⟩⟩ := hh
  · obtain ⟨_,U,hU,he⟩ := hh
    have ha : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,Rauzy.visits]
    rw [profile,ha,nil,zero_sub,neg_sub] at he
    rw [Edge.cost,ha,dotProduct_zero,sub_zero] at hU
    exact ⟨_,upper hs T hj hU he⟩
  obtain ⟨_,V,hV,hv⟩ := wrapped hs T hj hh
  exact ⟨_,upper hs T hj hV hv⟩

theorem top_bounds (hs : Solitary p) (T : End p w B C) (hj : j ∈ C)
    (hh : a ∈ Barrier.upperSet p z w j C) :
    a < L p z j + z j ∧ ∀ l, left p j l < left p w l → l ≠ j → a < L p z l := by
  obtain ⟨_,hv⟩ := upperPlain hs T hj hh
  constructor
  · have h := hv.first (distinct T hj)
    linarith
  intro l hl hh'
  have he := hv.inside hl hh'
  unfold L at *
  linarith

theorem nonterminal (hs : Solitary p) (T : End p w B C)
    (ht : ¬ Terminal p.bottom j) (hh : a ∈ Barrier.upperSet p z w j C) :
    a < height p z j := by
  rcases hh.2 with ⟨hh,_⟩ | ⟨hj,hh⟩
  · have hv := hh.2
    rw [Edge.cost,show vector ([] : List (Fin k)) = 0 by ext; simp [vector,Rauzy.visits],
      dotProduct_zero] at hv
    rw [height_roof]
    linarith only [hv]
  exact (ht (wrapped hs T hj hh).1).elim

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
