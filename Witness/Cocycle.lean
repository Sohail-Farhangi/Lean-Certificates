module
public import Witness.Digit
/-! The cocycle is a limit of coboundaries. Its value on the
exceptional infinite carry does not enter the finite computations. -/
@[expose] public section
noncomputable section
namespace Witness.Clock
open MeasureTheory Filter Finset
open scoped Classical
variable {X : Type*} [MeasurableSpace X] (C : Clock X) (T : ℕ → Tile)

def word (j : ℕ) (x : X) : ZMod 2 := (T j).color (C.digit j x)

def label (m : ℕ) (x : X) : ZMod 2 := ∑ j ∈ range m, C.word T j x

theorem label_meas (m : ℕ) : Measurable (C.label T m) := by
  unfold label word
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_of_countable (T i).color).comp (C.digit_meas i)

def changeBit (m : ℕ) (x : X) : ZMod 2 :=
  C.label T m (C.R.act step x) - C.label T m x

def chi (x : X) : ZMod 2 := if ∀ᶠ m in atTop, C.changeBit T m x = 1 then 1 else 0

theorem chi_meas : Measurable (C.chi T) := by
  apply Measurable.ite _ measurable_const measurable_const
  have eq : {x | ∀ᶠ m in atTop, C.changeBit T m x = 1} =
      ⋃ n : ℕ, ⋂ m ≥ n, {x | C.changeBit T m x = 1} := by
    ext; simp [eventually_atTop]
  rw [eq]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => measurableSet_eq_fun ?_ measurable_const
  exact ((C.label_meas T m).comp (C.R.preserves step).measurable).sub (C.label_meas T m)

theorem chi_exact {j : ℕ} {x : X} (h : C.read j x+1 < C.P j) :
    C.chi T x = C.changeBit T j x := by
  have he : ∀ᶠ m in atTop, C.changeBit T m x = C.changeBit T j x := by
    filter_upwards [eventually_ge_atTop j] with m hm
    unfold changeBit label
    rw [← sum_sub_distrib,← sum_sub_distrib]
    symm
    refine sum_subset (range_mono hm) (fun k _ hk => ?_)
    have hu := C.unchanged h (show j ≤ k by simpa using hk)
    change C.digit k (C.R.act step x) = _ at hu
    simp [word,hu]
  unfold chi
  split
  next h1 => exact (h1.and he).exists.choose_spec.1.symm.trans (h1.and he).exists.choose_spec.2
  next h1 =>
    have hn : C.changeBit T j x ≠ 1 := fun e => h1 (he.mono fun _ hm => hm.trans e)
    exact (show ∀ a : ZMod 2, a ≠ 1 → 0 = a by decide) _ hn

end Witness.Clock
