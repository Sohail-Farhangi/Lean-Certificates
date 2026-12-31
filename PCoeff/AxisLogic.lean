module

public import PCoeff.AxisBasic

/-! # Boolean closure of stabilized predicates -/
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

def Settled (U : ℝ → Prop) := ∃ b : Prop, ∀ᶠ u in 𝓝[>] (0:ℝ), U u ↔ b

theorem fixed_const (b : Prop) : Settled (fun _ ↦ b) :=
  ⟨b,Eventually.of_forall fun _ ↦ Iff.rfl⟩

theorem fixed_true (h : ∀ᶠ u in 𝓝[>] (0:ℝ), U u) : Settled U :=
  ⟨True,h.mono fun _ hu ↦ iff_true_intro hu⟩

theorem fixed_false (h : ∀ᶠ u in 𝓝[>] (0:ℝ), ¬ U u) : Settled U :=
  ⟨False,h.mono fun _ hu ↦ iff_false_intro hu⟩

theorem Settled.congr (h : Settled U) (he : ∀ᶠ u in 𝓝[>] (0:ℝ), U u ↔ V u) :
    Settled V := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,(he.and hb).mono fun _ ht ↦ ht.1.symm.trans ht.2⟩

theorem Settled.and (h : Settled U) (g : Settled V) : Settled (fun u ↦ U u ∧ V u) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := g
  exact ⟨b ∧ c,(hb.and hc).mono fun _ ht ↦ and_congr ht.1 ht.2⟩

theorem Settled.or (h : Settled U) (g : Settled V) : Settled (fun u ↦ U u ∨ V u) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := g
  exact ⟨b ∨ c,(hb.and hc).mono fun _ ht ↦ or_congr ht.1 ht.2⟩

theorem Settled.not (h : Settled U) : Settled (fun u ↦ ¬ U u) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨¬b,hb.mono fun _ hu ↦ not_congr hu⟩

theorem Settled.resolve (h : Settled U) :
    (∀ᶠ u in 𝓝[>] (0:ℝ), U u) ∨ (∀ᶠ u in 𝓝[>] (0:ℝ), ¬U u) := by
  obtain ⟨b,hb⟩ := h
  by_cases h : b
  · exact Or.inl (hb.mono fun _ hu ↦ hu.mpr h)
  exact Or.inr (hb.mono fun _ hu ↦ mt hu.mp h)

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
