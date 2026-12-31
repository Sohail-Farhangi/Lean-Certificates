module

public import PCoeff.FlareForbid

/-! # The gap is small on every fixed logarithmic scale -/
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
namespace Flare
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


theorem power_gap (h : End p i B C) (hc : Roomy q i N₀ u x) (hx : 0 < x i) :
    Hinge.size u ^ N₀ * spanLen C x ≤ k*x i := by
  have hb := h.valid.2.1
  rw [h.bottom] at hb
  obtain ⟨hi,hC⟩ := List.nodup_cons.mp (List.nodup_append.mp hb).2.1
  unfold spanLen
  rw [← List.sum_toFinset _ hC,Finset.mul_sum]
  calc
    _ ≤ ∑ _j ∈ C.toFinset, x i := by
      refine Finset.sum_le_sum fun j hj ↦ (hc.2.2 j ?_).le
      rintro rfl
      exact hi (List.mem_toFinset.mp hj)
    _ ≤ k*x i := by
      have hk : C.toFinset.card ≤ k := by simpa using Finset.card_le_univ C.toFinset
      simpa only [Finset.sum_const,nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (C.toFinset.card:ℝ) ≤ k) hx.le

theorem cubic (hL : 1 ≤ L) (hk : k ≤ L) :
    (k:ℝ) ≤ (L⁻¹)^2 * L^3 := by
  have h₀ := zero_lt_one.trans_le hL
  convert hk using 1
  field_simp

def sizeCost (k : ℕ) (L : ℝ) := (2*((L^3)^k))^5

theorem cost (k : ℕ) (L : ℝ) : sizeCost k L = 32*L^(15*k) := by
  unfold sizeCost
  rw [mul_pow,← pow_mul,← pow_mul,show 3*(k*5)=15*k by omega]
  norm_num

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
