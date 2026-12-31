module

public import PCoeff.YewGain

/-! # A completed run transmits the old winner to the new one -/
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
namespace Yew
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm

theorem finish (hp : q.Valid) (hy : ∀ m, 0 < y m)
    (ht : q = orient σ (A++[i]) (B++i::W)) (hj : j ∈ W)
    (hb : spanLen W y < y i) (hv : v ∈ Suspend.cone q) :
    ∃ l Y, Walk q l q ∧ Widths l y Y ∧ l ≠ [] ∧
      Y i ≤ spanLen W y ∧ (∀ m, m ≠ i → Y m = y m) ∧
      height q v i ≤ height q (undo l v) j ∧ i ∈ itinerary l j ∧ (∀ J, pole (J++l) i = pole J i) := by
  have hg := Order.span_pos hy (List.ne_nil_of_mem hj)
  obtain ⟨n,hn,hn'⟩ := Deck.final_lap zero_lt_one hg le_rfl
    (b:=y i) (d:=0) (by simpa using hy i)
  simp only [one_mul,sub_zero] at hn hn'
  have hpos : 0 < n := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle,Nat.cast_zero] at hn'
    linarith only [hn',hb]
  obtain ⟨hW,hi,l,hl⟩ := Deck.laps hp ht n
  obtain ⟨hw,he,_⟩ := Deck.sizes hl hi hy (sub_pos.mp hn)
  refine ⟨l,undo l y,hl.1,hw,?_,by linarith only [hn',he],?_,?_,?_,fun _ ↦ Deck.lap_pole hl hi⟩
  · rintro rfl
    have h₁ : 0 < (n:ℝ)*spanLen W y := by positivity
    rw [show undo [] y = y from hw.2.symm] at he
    linarith only [h₁,he]
  · intro m hm
    rw [hl.inv hi]
    simp [Order.atom,hm]
  · rw [Deck.lap_rise hp hl hW hj]
    exact (le_mul_of_one_le_left (height_nn hv i) (by exact_mod_cast hpos : (1:ℝ) ≤ n)).trans
      (le_add_of_nonneg_left (height_nn hv j))

  have ho : spanLen W (Pi.single j 1 : Space k) = 1 := by
    rw [spanLen,← List.sum_toFinset _ hW]
    simp [Pi.single_apply,hj]
  have hf := congrFun (transported l j) i
  rw [vector_one,hl.2,ho,mul_one,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hf
  have ht' : 0 < (n:ℝ) := by positivity
  by_contra he'
  rw [Cairn.absent he'] at hf
  by_cases h : i = j <;> simp [Order.atom,h] at hf <;> linarith

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
