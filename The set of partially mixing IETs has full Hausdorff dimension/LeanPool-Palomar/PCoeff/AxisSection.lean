module

public import PCoeff.AxisAsymptotic

/-! # Tests recover section measurability even at exceptional parameters -/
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


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ} {H₁ H₂ : Ω → ℝ}
    {B₁ B₂ : Ω → Prop} {γ : ℝ → Ω}
variable {J J₁ J₂ G₁ : Ω → Set ℝ}
open Defect.Riding PMix.Zip
variable {Z₁ X₁ : Ω → Fin k → ℝ}

open Plume
variable {P : Plan k}

variable {F : ℝ → Set (Joint k)}


theorem one_ray (hk : 0 < K) : ∃ η, Slice K η := by
  have hp : volume (Ico (0:ℝ) 1) ≠ 0 := by simp
  by_contra! hn
  refine hp (measure_mono_null (t:={η : ℝ | ¬ Clear η}) ?_ (ae_iff.mp generic))
  intro η hη h
  exact hn η ⟨hk,hη.1,h⟩

theorem Tests.meas (h : Tests P K F) (hk : 0 < K) (u : ℝ) : MeasurableSet (F u) := by
  obtain ⟨η,hη⟩ := one_ray hk
  have hm : Measurable (fun y : Joint k ↦ (u,y)) := measurable_const.prodMk measurable_id
  exact (h η hη 0).meas.preimage hm

theorem Tests.mask {G : ℝ → Set (Joint k)} (h : Tests P K F) (g : Tests P K G) :
    Tests P K (fun u ↦ F u ∩ G u) := fun η sl y ↦ (h η sl y).and (g η sl y)

theorem Tests.remove {G : ℝ → Set (Joint k)} (h : Tests P K F) (g : Tests P K G) :
    Tests P K (fun u ↦ F u \ G u) := fun η sl y ↦ (h η sl y).and (g η sl y).not

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
