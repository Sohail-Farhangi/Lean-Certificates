module

public import PCoeff.BasinNext

/-! # The two flags at a left edge and their increments -/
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


theorem post_cap (hp : p.Valid) (hc : z ∈ cone p) (ha : ∀ i, 0 < height p z i)
    (hd : 0 ≤ d) (hh : ∀ i, height p z i*d ≤ R) (i) : |z i| * d ≤ R := by
  have hl (m) := mul_le_mul_of_nonneg_right (up_le hc m) hd
  have hb (m) := mul_le_mul_of_nonneg_right (dn_le hc m) hd
  have hu (m) := mul_nonneg (hc.1 m) hd
  have hv (m) := mul_nonneg (hc.2 m) hd
  rw [← abs_of_nonneg hd,← abs_mul,abs_le]
  rcases some_after hp (ha i) with ⟨j,hj⟩|⟨j,hj⟩
  · have hg : Suspend.up p z j = Suspend.up p z i + z i := hj z
    have he := congrArg (· * d) hg
    constructor <;> linarith only [he,hl i,hl j,hu i,hu j,hh i,hh j]
  have hg : dn p z j = dn p z i - z i := by rw [dn,dn,hj z]; ring
  have he := congrArg (· * d) hg
  constructor <;> linarith only [he,hb i,hb j,hv i,hv j,hh i,hh j]

theorem width_cap (hc : z ∈ cone p) (hx : ∀ m, 0 < x m) (hd : 0 ≤ d)
    (ha : height p z ⬝ᵥ x ≤ 1) (hh : ∀ i, 1 ≤ R*(height p z i*d))
    (hr : 0 ≤ R) (m) : x m ≤ R*d := by
  have he : height p z m * x m ≤ 1 := (Finset.single_le_sum
    (f:=fun i ↦ height p z i*x i) (fun i _ ↦ mul_nonneg (height_nn hc i) (hx i).le)
    (Finset.mem_univ m)).trans ha
  linarith only [mul_le_mul_of_nonneg_right (hh m) (hx m).le,
    mul_le_mul_of_nonneg_left he (mul_nonneg hr hd)]

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
