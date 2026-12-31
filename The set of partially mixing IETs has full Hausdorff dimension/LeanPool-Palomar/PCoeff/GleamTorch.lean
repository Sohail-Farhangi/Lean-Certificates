module

public import PCoeff.GleamFence

/-! # The separation constraint removes no leading mass -/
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


theorem torch_settle (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hδ : 0 < δ) : Settle p i j w (torch p i j w δ) := by
  have hg := fan_sandwich L hk ho hδ (lamp_meas p i j w δ) (fun _ ↦ Subset.rfl)
    (lamp_le p i j w δ)
  refine ⟨fun u ↦ (lamp_meas ..).inter ((barrier_meas i j w u).preimage measurable_fst),
    fun u hu y hy ↦ hg.span u hu y hy.1,
    fun a u ha hu _ hy ↦ hg.small a u ha hu ⟨hy.1.1,hy.2⟩,?_⟩
  intro a u hc
  filter_upwards [hg.full a u hc] with ⟨x,z⟩ hs
  by_cases h : (x,z) ∈ jewel p i j w
  · filter_upwards [hs,hc.barrier L h.1.1] with t ht hf hy
    exact ⟨ht hy,hf⟩
  exact Eventually.of_forall fun _ hy ↦ (h hy).elim

theorem torch_limit (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hδ : 0 < δ) :
    Tendsto (fun u ↦ volume.real (torch p i j w δ u) / scale k u) (𝓝[>] 0)
      (𝓝 (leading p i j w)) :=
  (torch_settle L hk ho hδ).limit L (by omega) ho

end Strand

end Hinge

end Prism
end PMix.Fixed
