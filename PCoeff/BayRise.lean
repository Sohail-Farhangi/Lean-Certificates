module

public import PCoeff.BayMargin

/-! # The change of heights over one full lap -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}


open Tide

structure Rise (p : Rows (Fin k)) (i j : Fin k) (A B C D₁ : List (Fin k))
    (x z y v : Space k) (d : ℝ) : Prop where
  rows : Wharf p i j A B C D₁
  first : d ≤ y i
  same : ∀ m, m ≠ i → y m = x m
  same' : ∀ m, m ≠ i → v m = z m
  fixed : ∀ m, m ∉ D₁++[j] → height p v m = height p z m
  rose : ∀ m ∈ D₁++[j], height p v m = height p z m + height p z i

theorem fixed_height (hp : p.Valid) (hg : growsAt p i W 1 J) (hm : m ∉ W) :
    height p (undo J z) m = height p z m := by
  have hh : spanLen W (Pi.single m 1 : Space k) = 0 :=
    (Ink.blank fun n hn ↦ by
      have hn' : n ≠ m := by rintro rfl; contradiction
      simp [hn']).1
  rw [← vertical hg.1 hp,pole,hg.2,hh,mul_zero,zero_smul,add_zero,
    dotProduct_single,mul_one]

theorem after_lap (hwf : Wharf (face β p) i j A B C D₁)
    (hp : p.Valid) (h : d + spanLen (D₁++[j]) x ≤ x i) (hd : 0 < d) (hx : ∀ m, 0 < x m)
    (z : Space k) :
    ∃ J, Walk p J p ∧ Widths J x (undo J x) ∧
    Rise (face β p) i j A B C D₁ x (direct β z) (undo J x) (direct β (undo J z)) d := by
  have hb := hwf.bot
  have ht := hwf.top
  have ho : ∃ σ, p = orient σ ((A++j::B)++[i]) (C++i::(D₁++[j])) := by
    cases p with | mk U V =>
    cases β
    · refine ⟨.top,?_⟩
      change U = _ at ht
      change V = _ at hb
      subst U V; simp [orient]
    refine ⟨.bottom,?_⟩
    change V = _ at ht
    change U = _ at hb
    subst U V; simp [orient]
  obtain ⟨σ,hσ⟩ := ho
  obtain ⟨hn,hi,J,hg⟩ := Deck.laps hp hσ 1
  obtain ⟨hw,hj,_⟩ := Deck.sizes hg hi hx (by simp; linarith)
  refine ⟨J,hg.1,hw,hwf,by simpa [hj,le_sub_iff_add_le] using h,?_,?_,?_,?_⟩
  · intro m hm
    rw [hg.inv hi]; simp [Order.atom,hm]
  · intro m hm
    have hh : undo J z m = z m := by rw [hg.inv hi]; simp [Order.atom,hm]
    cases β <;> simp [direct,hh]
  · intro m hm
    rw [face_height,face_height,fixed_height hp hg hm]
  intro m hm
  rw [face_height,face_height,Deck.lap_rise hp hg hn hm,Nat.cast_one,one_mul]

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
