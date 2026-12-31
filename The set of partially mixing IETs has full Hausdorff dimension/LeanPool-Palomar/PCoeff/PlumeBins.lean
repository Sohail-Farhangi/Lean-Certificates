module

public import PCoeff.PlumePack

/-! # A countable profile cover independent of the geometric parameters -/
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

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

variable {P : Plan k}

def bins (k n : ℕ) :=
  {a : Joint k | ∃ v : Tags k n, (∀ m, Band (a.1 m) (v.1 m) ∧ Band (a.2 m) (v.2 m)) ∧
    (n = 0 ∨ ∃ m, k*n < max (v.1 m).val (v.2 m).val)}

theorem bins_cover (i : Fin k) : ⋃ n, bins k n = univ := by
  refine eq_univ_of_forall fun ⟨x,z⟩ ↦ ?_
  choose f hf using fun m ↦ choose_band (x m)
  choose g hg using fun m ↦ choose_band (z m)
  obtain ⟨n,hn,he⟩ := marked_level (fun m ↦ max (f m) (g m)) i
  let F : Labels k n := fun m ↦ ⟨f m,(le_max_left _ _).trans_lt (hn m)⟩
  let G : Labels k n := fun m ↦ ⟨g m,(le_max_right _ _).trans_lt (hn m)⟩
  exact mem_iUnion.mpr ⟨n,(F,G),fun m ↦ ⟨hf m,hg m⟩,he⟩

theorem band_meas (n : ℕ) : MeasurableSet {s : ℝ | Band s n} := by
  have he (s : ℝ) : Band s n ↔ |s| ≤ 8*2^n ∧ (0 < n → (2:ℝ)^n ≤ |s|) ∧
      (n = 0 ∨ 4 < |s|) := by
    constructor
    · intro h
      refine ⟨h.high,h.low,?_⟩
      exact or_iff_not_imp_left.mpr fun hn ↦ lt_of_not_ge (fun hh ↦ hn (h.zero hh))
    rintro ⟨ha,hb,hc⟩
    exact ⟨ha,hb,fun hh ↦ hc.resolve_right (not_lt.mpr hh)⟩
  have hu : Measurable (fun s : ℝ ↦ |s|) := by fun_prop
  simp only [he,ofPred_and,ofPred_forall,ofPred_or]
  exact (measurableSet_le hu measurable_const).inter ((MeasurableSet.iInter
    fun _ ↦ measurableSet_le measurable_const hu).inter
      ((MeasurableSet.const _).union (measurableSet_lt measurable_const hu)))

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
