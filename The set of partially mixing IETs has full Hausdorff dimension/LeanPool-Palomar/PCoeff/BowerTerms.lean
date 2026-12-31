module

public import PCoeff.BowerSweep

/-! # Constants for selecting two significant rotations -/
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
namespace Bower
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


structure Terms (T : Shining π) (B Q U A E R : ℝ) (N : ℕ) : Prop where
  many : 1 ≤ (k:ℝ)
  width : 1 ≤ B
  margin : wallRate T ≤ Q
  height : wallRate T ≤ U
  size : 0 < A
  total : k*A < (Speed.length T.L)⁻¹
  error : 0 < E
  expense : k*U + (Bank.costFactor k*B*Q + k*(2*wallRate T)) ≤ E
  jump : k*B ≤ N
  broad : 16*need N*Q ≤ U
  fee : 1 ≤ R
  rival : k*(2*E) ≤ (Speed.length T.L)⁻¹*R

def Stage (T : Shining π) (Q U A E a u : ℝ) (N : ℕ) :=
  0 < u ∧ N*(Q*u) < a ∧ U*u ≤ A ∧ k*A + E*u ≤ (Speed.length T.L)⁻¹

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

theorem Terms.stage (h : Terms T B₀ Q₀ U₀ A₂ E₂ R N₀) (ha : 0 < a) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), Stage T Q₀ U₀ A₂ E₂ a u N₀ := by
  have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht (b : ℝ) : Tendsto (fun u : ℝ ↦ b*u) (𝓝[>] 0) (𝓝 0) := by simpa using hi.const_mul b
  filter_upwards [unit_small,(ht (N₀*Q₀)).eventually (gt_mem_nhds ha),
    (ht U₀).eventually (gt_mem_nhds h.size),
    (ht E₂).eventually (gt_mem_nhds (sub_pos.mpr h.total))] with u hu h₁ h₂ h₃
  exact ⟨hu.1,by rwa [← mul_assoc],h₂.le,by linarith only [h₃]⟩

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
