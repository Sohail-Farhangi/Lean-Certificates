module

public import PCoeff.AxisProfile

/-! # Limits are additive on disjoint families of finite volume -/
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


structure Limit (F : ℝ → Set (Joint k)) : Prop where
  finite : ∀ u ∈ Ioo (0:ℝ) 1, volume (F u) ≠ ∞
  tends : ∃ c : ℝ, Tendsto (fun u ↦ volume.real (F u) / scale k u) (𝓝[>] 0) (𝓝 c)

theorem Limit.assemble {G : ℝ → Set (Joint k)}
    (hm : ∀ u, MeasurableSet (F u ∩ G u))
    (h : Limit (fun u ↦ F u ∩ G u)) (g : Limit (fun u ↦ F u \ G u)) :
    Limit F := by
  have hd (u) : Disjoint (F u \ G u) (F u ∩ G u) :=
    Set.disjoint_left.mpr fun _ hh hg ↦ hh.2 hg.2
  have he (u) : (F u \ G u) ∪ (F u ∩ G u) = F u := by ext; simp
  constructor
  · intro u hu
    have hh := measure_union_le (μ:=volume) (F u \ G u) (F u ∩ G u)
    rw [he] at hh
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨g.finite u hu,h.finite u hu⟩) hh
  obtain ⟨a,ha⟩ := g.tends
  obtain ⟨b,hb⟩ := h.tends
  refine ⟨a+b,(ha.add hb).congr' ?_⟩
  filter_upwards [unit_small] with u hu
  rw [← add_div,← measureReal_union (hd u) (hm u) (g.finite u hu) (h.finite u hu),he]

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
