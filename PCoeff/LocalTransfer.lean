module

public import PCoeff.LocalAdjust

/-! # Transfer of lattice avoidance through a change of initial height -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

open Matrix PMix.Wedge
open scoped Matrix
variable {k : ℕ} {A : ι → Square k} {δ : ℝ} {x y : Row k}

omit [Fintype ι] in
theorem transfer (T : Settings A) (ha : ∀ i, Admissible δ (A i))
    {n : ℕ} {s t : ℝ} (w : List ι)
    (he : T.B^n * ‖s • y - t • x‖ ≤ T.η/2) :
    visits A T.η y s w n ⊆ visits A (T.η/2) x t w n := by
  intro j hj
  obtain ⟨hj,hz⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,?_⟩
  rintro ⟨z,hg,hz'⟩
  apply hz
  refine ⟨z,hg,?_⟩
  let M := multiply A (w.take j)
  have hM : ‖(s • y - t • x) ᵥ* M‖ ≤ T.η/2 := by
    apply ((Stretch.words ha T.stretch (w.take j)).upper _).trans
    apply le_trans _ he
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans T.two)
      ((List.length_take_le _ _).trans (mem_range.mp hj).le)) (norm_nonneg _)
  rw [sub_vecMul,smul_vecMul,smul_vecMul] at hM
  change ‖z - t • (x ᵥ* M)‖ ≤ T.η/2 at hz'
  change ‖z - s • (y ᵥ* M)‖ ≤ T.η
  rw [show z - s • (y ᵥ* M) =
    z - t • (x ᵥ* M) - (s • (y ᵥ* M) - t • (x ᵥ* M)) by abel]
  apply (norm_sub_le _ _).trans
  exact (add_le_add hz' hM).trans_eq (add_halves _)

end PMix.Fixed.LocalTest
