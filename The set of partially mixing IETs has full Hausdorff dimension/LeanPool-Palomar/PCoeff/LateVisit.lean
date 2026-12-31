module

public import PCoeff.Survivor
public import PCoeff.Reenter

/-! # Combining the eventual absences for a finite list -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]

open Pressure
variable {α : Type} {G : Gauge α} {n m : ℕ} {p : ℝ}


variable (T : Atlas G d)

def itinerary (T : Atlas G d) (y : Space d) (x : ℕ → α) :=
  ∀ j : ℕ, ∃ z : Space d, (∀ q, z ∈ T.tile (tail x j q)) ∧ y ∈ reenter {z}

theorem late_mem {y : Space d} {x : ℕ → α} (h : itinerary T y x)
    (F : Finset (Word α n)) (ha : ∀ w ∈ F, ∀ᶠ j in atTop, tail x j n ≠ w) :
    y ∈ reenter (T.survivor (↑F : Set (Word α n))ᶜ) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((eventually_all_finset F).mpr ha)
  obtain ⟨z,hz,hy⟩ := h j
  have hs : z ∈ T.survivor (↑F : Set (Word α n))ᶜ := by
    refine ⟨fun i ↦ x (j+i),?_,?_⟩
    · intro m
      have he : tail (fun a ↦ x (j+a)) 0 m = tail x j m := by ext; simp [tail]
      rw [he]
      exact hz m
    intro i hi
    have he : tail (fun a ↦ x (j+a)) i n = tail x (j+i) n := by
      ext
      simp [tail,add_assoc]
    exact hj _ (Nat.le_add_right j i) _ hi he.symm
  obtain ⟨M,u,⟨hu,hm⟩,he⟩ := Set.mem_iUnion.mp hy
  rw [Set.mem_singleton_iff.mp hu] at hm he
  exact reenter_mem M hs hm he

end Upper

end Radial

end PMix.Fixed
