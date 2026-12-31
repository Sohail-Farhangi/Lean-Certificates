module

public import PCoeff.AxisDisjoint

/-! # Families inside the negligible envelope have zero leading coefficient -/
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


open Dock

theorem negligible (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (ha : 0 < a) (h : ∀ u, 0 < u →
      F u ⊆ Dock.region p (Cavity.compacted p i (a*u)) (readWidth i)) : Limit F := by
  obtain ⟨R,hr,hb⟩ := Cavity.small_bound hp ho i ha
  have ht (u) (hu : u ∈ Ioc (0:ℝ) 1) : volume (F u) ≤ ENNReal.ofReal (R*u^(k-1)) :=
    (measure_mono (h u hu.1)).trans (hb u hu)
  refine ⟨fun u hu ↦ ((ht u ⟨hu.1,hu.2.le⟩).trans_lt ENNReal.ofReal_lt_top).ne,
    0,decay F 1 (by simp) hr ?_⟩
  intro u hu; simpa using ht u hu

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
