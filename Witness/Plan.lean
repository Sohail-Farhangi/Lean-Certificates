module
public import Witness.Chart
/-! Level coordinates and their uniform law. -/
@[expose] public section
noncomputable section
namespace Witness.Tower
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X]

structure Plan (C : Clock X) where
  E : ℕ → Offsets
  A : ∀ j, Chart (C.P j)
  put : ∀ j m, m < C.P (j+1) → (A j).read (m % C.P j) + 1 < C.P j →
    (A (j+1)).read m = (E j).start (C.P j) (m / C.P j) + (A j).read (m % C.P j)

namespace Plan
variable {C : Clock X}

def cuts (C : Clock X) (E : ℕ → Offsets) : Plan C where
  E := E
  A := Nat.rec (motive := fun i => Chart (C.P i)) (Chart.initial _)
    (fun j A => ((E j).build (C.positive j) (C.factor j) A).choose)
  put j := ((E j).build (C.positive j) (C.factor j) _).choose_spec

variable (B : Plan C)

def level (j : ℕ) (x : X) := (B.A j).read (C.read j x)

theorem bound (j : ℕ) (x : X) : B.level j x < C.P j := (B.A j).lt (C.bound j x)

theorem meas (j : ℕ) : Measurable (B.level j) :=
  (measurable_of_countable (B.A j).read).comp (C.measurable j)

theorem raw (j : ℕ) (x : X) : (B.A j).back (B.level j x) = C.read j x :=
  (B.A j).inv (C.bound _ _)

theorem stack {j : ℕ} {x : X} (hx : B.level j x + 1 < C.P j) :
    B.level (j+1) x = (B.E j).start (C.P j) (C.digit j x) + B.level j x := by
  have h := B.put j _ (C.bound (j+1) x)
  rw [C.compatible (Nat.le_succ j)] at h
  exact h hx

theorem lower {j k : ℕ} {x y : X} (hj : j ≤ k) (h : B.level k x = B.level k y) :
    B.level j x = B.level j y := by
  have hh := congrArg (B.A k).back h
  rw [B.raw,B.raw] at hh
  exact congrArg (B.A j).read (by rw [← C.compatible hj x,← C.compatible hj y,hh])

theorem exhausts : Exhausts B.level := by
  constructor
  · intro j k hj
    refine ⟨fun m => (B.A j).read ((B.A k).back m % C.P j),funext fun x => ?_⟩
    simp only [Function.comp_apply,B.raw,C.compatible hj]
    rfl
  · apply le_antisymm
    · apply le_trans (le_of_eq C.exhausts.generates)
      apply MeasurableSpace.generateFrom_le
      rintro _ ⟨j,D,rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨j,(B.A j).back ⁻¹' D,?_⟩
      ext x; simp only [Set.mem_preimage,B.raw]
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨j,D,rfl⟩
      exact (B.meas j) (Set.to_countable D).measurableSet

theorem point (j a : ℕ) (ha : a < C.P j) :
    C.R.measure.real {x | B.level j x = a} = 1 / C.P j := by
  have eq : {x | B.level j x = a} =
      C.read j ⁻¹' (({(B.A j).back a} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,mem_coe,mem_singleton]
    constructor
    · intro h
      rw [← B.raw j x,h]
    · intro h
      rw [level,h,(B.A j).right ha]
  rw [eq,C.mass _ _ (singleton_subset_iff.mpr (mem_range.mpr ((B.A j).back_lt ha))),
      card_singleton,Nat.cast_one]

theorem mass (j : ℕ) (D : Finset ℕ) (hd : D ⊆ range (C.P j)) :
    C.R.measure.real (B.level j ⁻¹' (D : Set ℕ)) = D.card / (C.P j : ℝ) := by
  rw [read_measure (B.meas j) D _ (fun a h => B.point j a (mem_range.mp (hd h)))]
  ring

end Plan
end Witness.Tower
