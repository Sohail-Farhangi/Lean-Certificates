module

public import PCoeff.MapleCross
public import PCoeff.MapleAfter

/-! # Induction along all maximal runs of a path -/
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
namespace Maple
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

open Willow Wren

theorem Screen.bound (S₀ : Screen σ D t A₀ p l x z)
    (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) (hz : z ∈ cone p)
    (hv : ∀ m, 0 < height p z m) (ha : 0 ≤ A₀) (hu : 0 ≤ t)
    (hi : Metered σ D t A₀ x (wing σ p z) (height p z) l)
    {n : ℕ} (hl : l.length ≤ n) :
    ∀ m, D < y m → height q (undo l z) m ≤ capK k A₀*t := by
  have hempty (v : Space k) : undo [] v = v := by simp [undo,product]
  induction n using Nat.strong_induction_on generalizing p x z l with
  | h n ih =>
    cases l with
    | nil =>
      cases h
      obtain rfl := hw.2
      intro m hm
      rw [hempty]
      apply Willow.finish hi ha hu hm
      rw [Cliff.parts σ]
      have hh := S₀.flag (List.prefix_refl _) (.nil _) hw _ hm
      rw [hempty] at hh
      exact add_le_add le_rfl hh
    | cons e l =>
      obtain ⟨M,J,rfl,hs,hn⟩ := chop e l
      have h₁ : J.length < n := by simp only [List.length_cons,List.length_append] at hl; omega
      rw [← List.cons_append] at h hw hi S₀ ⊢
      obtain ⟨r,Y,hM,hY,hJ,hy⟩ := slice_path h hw
      have h₂ := S₀.after hM hY
      have h₃ := S₀.flag (M:=[]) List.nil_prefix (.nil _) (show Widths [] x x from ⟨hw.positive,rfl⟩)
      have h₄ : e::M <+: (e::M)++J := ⟨J,rfl⟩
      have h₅ := S₀.flag h₄ hM hY
      have h₆ := S₀.cost (M:=[]) (by exact h₄) (.nil _) (show Widths [] x x from ⟨hw.positive,rfl⟩)
        hM hY hs
      rw [hempty] at h₃ h₆
      rw [List.nil_append] at h₆
      have h₇ (m) := (hv m).trans_le (height_mono hM hp hz m)
      have h₈ := cross_run hM hp hY hz hs hJ hn ha hu h₃ h₅ h₆ h₇ hi
      rw [undo_append hM hJ]
      exact ih J.length h₁ h₂ hJ (hM.valid hp) hy (undo_cone hM hp hz) h₇ h₈ le_rfl

end Maple

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
