module

public import PCoeff.PoplarCrossing

/-! # Pigeonholing the losing label of the first breach -/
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
namespace Poplar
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


theorem scales (F : Fin (k+1) → ℝ) (hh : ∀ n, Breach (F n) t p l x z) :
    ∃ n m, n < m ∧ ∃ i, Crossing (F n) (F m) t p l x z i := by
  choose f hf using fun n ↦ crossing (hh n)
  obtain ⟨n,m,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨n,m,h,_,combine (hf n) (he.symm ▸ hf m)⟩
  exact ⟨m,n,h,_,combine (hf m) (he ▸ hf n)⟩

theorem simultaneously (hg : Gauge T a K) (hδ : 0 < δ)
    (F : Fin (k+1) → ℝ) (hF : ∀ n, 2 ≤ F n) (hF' : ∀ n, 2/δ ≤ F n)
    (hQ : wallRate T ≤ Q₀) :
    ∀ᶠ v in usual T, ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, v.2.1 = widthMap H x →
      x ∈ slice T.R → v.2.2 ∈ inlet T.row T.L → Wins H v.1 x v.2.2 f → Pin H x v.2.2 f δ →
      ∀ {d}, d = |T.row.jump v.2.1 ⬝ᵥ f| → δ ≤ d*(height T.row v.2.2 ⬝ᵥ f) →
        ∃ n m, n < m ∧ ∃ i, Crossing (F n*d) (F m*d) (Q₀*v.1/d) T.row (spell H) v.2.1 v.2.2 i := by
  have h := eventually_all.mpr (fun n ↦ Beech.division hg hδ (hF n) (hF' n) hQ)
  filter_upwards [h] with v hv H x f he hx hz hf hp d hs ht
  apply scales (fun n ↦ F n*d)
  exact fun n ↦ by
    obtain ⟨M,hM,q,l,y,e,hl,hh⟩ := hv n he hx hz hf hp hs ht
    exact ⟨q,l,y,e,hl.trans hM,hh⟩

end Poplar

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
