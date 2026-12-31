module

public import PCoeff.Combo
public import PCoeff.Buffer

/-! # Partition by a buffer block -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}

open scoped Function

def atom (W : Window ι X) (l : ℤ) {n : ℕ} (w : Word ι n) : Set X :=
  {x | block W n l x = w}

omit [MeasurableSpace X] in
theorem cyl_atom (l : ℤ) (w : Word ι n) :
    Cylinder W.letters l (l+n-1) (atom W l w) := cyl_block W n l {w}

variable [Countable ι]

theorem atom_sum {j : ℤ} {U : Set X} (hU : MeasurableSet U)
    (h : ∀ w : Word ι n, MeasurableSet (atom W (j:ℤ) w)) :
    HasSum (fun w : Word ι n ↦ μ.real (U ∩ atom W (j:ℤ) w)) (μ.real U) := by
  let A := fun w : Word ι n ↦ U ∩ atom W (j:ℤ) w
  have hd : Pairwise (Disjoint on A) := by
    intro w v h
    exact disjoint_left.mpr fun x hw hv ↦
      h (Eq.trans (Eq.symm (show block W n j x = w from hw.2)) hv.2)
  have he : ⋃ w, A w = U := by
    ext x
    exact ⟨fun h ↦ (mem_iUnion.mp h).elim fun _ hw ↦ hw.1,
      fun h ↦ mem_iUnion.mpr ⟨block W n j x,h,rfl⟩⟩
  have hs := measure_iUnion (μ := μ) hd (fun w ↦ hU.inter (h w))
  rw [he] at hs
  have ht := ENNReal.hasSum_toReal (hs.symm.trans_ne (measure_ne_top μ U))
  rw [← ENNReal.tsum_toReal_eq (fun w ↦ measure_ne_top μ (A w)),← hs] at ht
  exact ht

theorem all_atoms {l : ℤ} (h : ∀ w : Word ι n, MeasurableSet (atom W l w)) :
    HasSum (fun w : Word ι n ↦ μ.real (atom W l w)) 1 := by
  simpa using (atom_sum (μ := μ) MeasurableSet.univ h)

end Rare
end PMix.Fixed
