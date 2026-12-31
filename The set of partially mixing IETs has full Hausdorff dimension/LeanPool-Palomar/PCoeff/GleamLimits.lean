module

public import PCoeff.GleamFull

/-! # The sharp fan coefficient is unaffected by trimming -/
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
open Mosaic Thread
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


theorem fan_sandwich (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hδ : 0 < δ) (hm : ∀ u, MeasurableSet (Y₀ u))
    (h₁ : ∀ u, lamp p i j w δ u ⊆ Y₀ u) (h₂ : ∀ u, Y₀ u ⊆ globe p i j w u) :
    Settle p i j w Y₀ := by
  refine ⟨hm,fun u hu y hy ↦ (globe_ends L hk ho hu (h₂ u hy)).1,?_,?_⟩
  · intro a u _ hu y hy
    exact globe_crop L hk ho hu a ⟨h₂ u hy.1,hy.2⟩
  intro a u hc
  filter_upwards [lamp_full L hδ hc] with y hy
  filter_upwards [hy] with t ht hd
  exact h₁ _ (ht hd)

theorem lamp_limit (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hδ : 0 < δ) :
    Tendsto (fun u ↦ volume.real (lamp p i j w δ u) / scale k u) (𝓝[>] 0)
      (𝓝 (leading p i j w)) :=
  (fan_sandwich L hk ho hδ (lamp_meas p i j w δ) (fun _ ↦ Subset.rfl)
    (lamp_le p i j w δ)).limit L (by omega) ho

theorem globe_limit (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty) :
    Tendsto (fun u ↦ volume.real (globe p i j w u) / scale k u) (𝓝[>] 0)
      (𝓝 (leading p i j w)) :=
  (fan_sandwich L hk ho zero_lt_one (globe_meas p i j w) (lamp_le p i j w 1)
    (fun _ ↦ Subset.rfl)).limit L (by omega) ho

end Strand

end Hinge

end Prism
end PMix.Fixed
