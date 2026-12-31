module

public import PCoeff.CapeSteps
public import PCoeff.CapeClear

/-! # Simultaneous control of the multiple and of its test grid -/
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
namespace Cape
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


theorem Schedule.adapt (hs : Schedule k b₁ L c₁ A₀ N₀) (hr : ready A₀ N₀ c₁ R)
    (hd : 0 < d) (hh : 0 < h₁) (ht : 0 ≤ t) (hg : |g| ≤ k*(b₁*d)) (hl : t*d ≤ L)
    (hb : c₁ < b*h₁) (hi : R*(h₁*d) < 1) (he : c₁/2 < t*|g|) :
    |g| ≤ b ∧ ∃ n : ℕ, 0 < n ∧ |n*g| ≤ R*d ∧ 2*|n*g| < b ∧
      Fit k (3*A₀+1) (N₀*N₀) n b g h₁ d t (t/A₀) := by
  have h₁' := (half_pos hs.positive).trans he
  have h₂ := pos_of_mul_pos_left h₁' (abs_nonneg _)
  have h₃ := pos_of_mul_pos_right h₁' ht
  have h₄ : |g| ≤ N₀*d := hg.trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs.jump hd.le)
  obtain ⟨hτ,hτ',hA⟩ := hs.steps h₂
  obtain ⟨n,hn,hn',hf⟩ := fit hs.count hd h₃ h₄ hτ hτ' hA
    (hs.width hh ht hg hl hb) (hs.time hr hd hh hi he)
  have h₅ := lt_of_mul_lt_mul_right ((hs.clear hr hd hh hi).2.trans hb) hh.le
  exact ⟨by linarith only [h₄,h₅,hd,abs_nonneg g],
    n,hn,hn'.trans (mul_le_mul_of_nonneg_right hr.1 hd.le),
    by linarith only [hn',h₅],hf⟩

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
