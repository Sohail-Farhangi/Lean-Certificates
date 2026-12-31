module

public import PCoeff.HelmShort
public import PCoeff.FlintVisit
public import PCoeff.KeelExtract
public import PCoeff.TwinWidths

/-! # Extraction away from the terminal, allowing a pure power in the original comparison -/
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
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


open Riding.Keel

theorem any_win (hr : Solitary T.row) (he : Entrance T (widthMap H x) z) (hf : Wins H u x z f)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hN₁ : Walk q N T.row) (hN₂ : Widths N y b') (hN₃ : M++N = spell H)
    (h₀ : 0 ≤ u) (hi : 2*d < y i)
    (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hd : 0 < d) (hd' : d ≤ T.eps)
    (ht : 0 ≤ height T.row z ⬝ᵥ f)
    (hl : missed T.row (widthMap H x) f < height q (undo M z) i * (y i-d))
    (hg : |q.jump y i| + d ≤ y i) (hg' : |q.jump y i| ≤ T.eps)
    (hb : height T.row z ⬝ᵥ f ≤ N₀ * height q (undo M z) i)
    (hN : |q.jump y i| + N₀*|q.jump y i| ≤ n₀*d) :
    Wins H (price N₀ n₀*u) x z (pole M i) := by
  subst d
  have hx := slice_normal T.cut he.wide
  have hc := source_base T.cut T.standard he.tall
  have hm (j) := (height_le hc.1 j).trans_eq hc.2
  have hh := he.ahead h i
  rw [missed_eq T.standard.1 hx.1 rfl] at hl
  obtain ⟨a,b,ha,hb',hw'⟩ := Flint.wide h T.standard.1 hw hx hm hh.le hl
  obtain ⟨h₁,h₂⟩ := forced_power (h.valid T.standard.1) (h.width_iff.mp hw).1 ha hb' hw'

  by_cases hv : height q (undo M f) i = 0
  · have ha' := power_wins (C:=T.toChanneled) hr he.tall hf h hw hN₁ hN₂ hN₃ (h₂ hv) hi
    have hA := T.small.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
    have he' : u ≤ price N₀ n₀ * u := le_mul_of_one_le_left h₀
      (le_add_of_nonneg_right (by positivity))
    exact ⟨ha'.1,ha'.2.1,(mul_le_mul_of_nonneg_right (sub_le_sub_left he' _) hA.le).trans ha'.2.2⟩
  obtain ⟨_,hR,_⟩ := T.toChanneled.room he.wide he.tall
  have hA := T.small.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
  exact ⟨short_label h hw ha hw' hf.1,
    Riding.Keel.extract hR hA he.sep hd' hf.2 h hw (widths_independent h hw he.ind)
      h₁ hv hd ht hg hb hN hg' hh⟩

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
