module

public import PCoeff.PineColumn
public import PCoeff.TorchOuter

/-! # Pricing an exterior flag for an arbitrary gap -/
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


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Pine
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch

open Beech Riding.Ria

open Poplar Riding.Dike

open Elm Ash
variable {wn : ℕ → ℝ}

open Yew Rowan
variable {L₀ L₁ L₂ : ℝ}

theorem rear (hk : 4 ≤ k) (hr : Solitary T.row) (he : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (hs : d = |T.row.jump x ⬝ᵥ f|) (hd : 0 < d)
    (h : Walk T.row M q) (hw : Widths M x y) (hij : i ≠ j) (hy : d ≤ y i)
    (hi : i ∉ W) (hj : j ∉ W) (hn : W.Nodup)
    (hv : ∀ m ∈ W, height q (undo M z) i ≤ wing σ q (undo M z) m)
    (hg : |q.jump y i| = spanLen W y) :
    min (height q (undo M z) i) (wing σ q (undo M z) j) *
      min (y j) d ≤ wallRate T*u := by
  rcases le_or_gt (spanLen W y) d with hl|hl
  · exact Torch.rear hk hr he hu hf hs hd h hw hij hy hi hj hn hv hg hl
  have hx := (h.width_iff.mp hw).1
  have hb : d ≤ sumClip W.toFinset y d := by
    by_cases hm : ∃ m ∈ W.toFinset, d ≤ y m
    · obtain ⟨m,hm,h₁⟩ := hm
      exact (min_eq_right h₁).ge.trans (Finset.single_le_sum
        (f:=fun j ↦ min (y j) d) (fun j _ ↦ le_min (hx j).le hd.le) hm)
    push Not at hm
    rw [spanLen,← List.sum_toFinset _ hn] at hl
    exact hl.le.trans_eq (Finset.sum_congr rfl fun m hh ↦ (min_eq_left (hm m hh).le).symm)
  let a := min (height q (undo M z) i) (wing σ q (undo M z) j)
  have hz := undo_cone h T.standard.1 (source_base T.cut T.standard he.tall).1
  have ha : 0 ≤ a := le_min (he.ahead h i).le (wing_nn hz σ j)
  have hh : ∀ m ∈ insert j W.toFinset, a ≤ wing σ q (undo M z) m := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact min_le_right ..
    exact (min_le_left ..).trans (hv m (List.mem_toFinset.mp hm))
  have hc := Deck.cumulative hk hr he hu hf h hw rfl (hs ▸ hd) ha hh
  rw [← hs,sumClip,Finset.sum_insert (by simpa using hj)] at hc
  exact (mul_le_mul_of_nonneg_left (by unfold sumClip at hb; linarith only [hb] :
    min (y j) d ≤ min (y j) d + (∑ m ∈ W.toFinset, min (y m) d) - d) ha).trans hc

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
