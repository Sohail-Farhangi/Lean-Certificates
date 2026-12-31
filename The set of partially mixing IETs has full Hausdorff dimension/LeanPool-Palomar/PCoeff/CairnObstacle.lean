module

public import PCoeff.CairnLap

/-! # A large untouched or previously tall label after one lap -/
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
namespace Cairn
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
theorem self_touch (hg : growsAt p i W 1 J) (hi : i ∉ W) : i ∈ itinerary J i := by
  have ho : spanLen W (Pi.single i 1 : Space k) = 0 :=
    (Ink.blank fun n hn ↦ by
      simp [show n ≠ i by rintro rfl; contradiction]).1
  have he := congrFun (transported J i) i
  by_contra hv
  rw [absent hv,vector_one,hg.2,ho,mul_zero,zero_smul,add_zero,Pi.single_eq_same] at he
  exact zero_ne_one he

theorem obstacle (hp : p.Valid) (ht : p = orient σ (A++[i]) (B++i::W))
    (hx : ∀ m, 0 < x m) (hz : ∀ m, 0 < height p z m)
    (hl : spanLen W x < x i) (hh : 4*height p z i ≤ t)
    (hb : 0 ≤ b) (hc : ¬ Riding.Spray.Thin p x z i t (k*b)) :
    ∃ j, j ≠ i ∧ b/2 < x j * height p z j ∧
      (j ∈ W → t < 4*height p z j) := by
  obtain ⟨hn,hi,J,hg⟩ := laps hp ht 1
  obtain ⟨hw,_,_⟩ := sizes hg hi hx (by simpa using hl)
  obtain ⟨j,hj,h₀⟩ := Riding.Spray.gap hg.1 hp hw hz hb hc
  have h₁ (hm : i ∈ itinerary J j) : t/2 < height p (undo J z) j := by
    rw [← Traverse.cost_label hg.1 hp]
    exact lt_of_not_ge fun he ↦ h₀ (dense_of_short hz hm he)
  have hji : j ≠ i := by
    rintro rfl
    have h₂ := h₁ (self_touch hg hi)
    rw [untouched hp hg hi] at h₂
    linarith only [h₂,hh,hz j]
  rw [show undo J x j = x j by rw [hg.inv hi]; simp [Order.atom,hji]] at hj
  refine ⟨j,hji,?_⟩
  by_cases hm : j ∈ W
  · have h₂ := h₁ (touched hg hn hm)
    rw [lap_rise hp hg hn hm,Nat.cast_one,one_mul] at hj h₂
    have h₃ : height p z i ≤ height p z j := by linarith only [hh,h₂]
    exact ⟨by linarith only [hj,mul_le_mul_of_nonneg_left h₃ (hx j).le],
      fun _ ↦ by linarith only [h₂,hh]⟩
  rw [untouched hp hg hm] at hj
  exact ⟨by linarith only [hb,hj],fun h ↦ (hm h).elim⟩

end Cairn

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
