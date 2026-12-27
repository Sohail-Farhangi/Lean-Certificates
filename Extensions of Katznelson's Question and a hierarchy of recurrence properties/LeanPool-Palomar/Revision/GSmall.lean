module
public import Revision.GPhase

/-! The phase filter, and the uniqueness of approximating integers within half a unit. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


def around : Filter ℤ where
  sets := {A | Witness.Near (fun n => n ∈ A)}
  univ_sets := Near.always fun _ => trivial
  sets_of_superset h hs := Witness.Near.mono h (fun _ => @hs _)
  inter_sets h k := Witness.Near.and h k

theorem around_iff (P : ℤ → Prop) :
    (∀ᶠ n in around, P n) ↔ Witness.Near P := Iff.rfl

theorem small_phase {f : Phase} (hf : Centered f) :
    Tendsto (fun n => f n - rnd (f n)) around (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  simp only [Real.dist_eq,sub_zero]
  exact Witness.Near.test hf he

theorem small_sum {f g : Phase} (hf : Centered f) (hg : Centered g) :
    ∀ᶠ n in around, rnd (f n + g n) = rnd (f n) + rnd (g n) := by
  filter_upwards [(around_iff _).mpr (Witness.Near.test hf (by norm_num : (0:ℝ) < 1/4)),
    (around_iff _).mpr (Witness.Near.test hg (by norm_num : (0:ℝ) < 1/4))] with n h k
  rw [rnd,neg_eq_iff_eq_neg,Int.floor_eq_iff,Int.cast_neg,Int.cast_add]
  rw [abs_lt] at h k
  constructor <;> linarith

theorem exact_rnd {x : ℝ} {z : ℤ} (h : |x - z| < 1/2) : rnd x = z := by
  rw [rnd,neg_eq_iff_eq_neg,Int.floor_eq_iff,Int.cast_neg]
  rw [abs_lt] at h
  constructor <;> linarith

end Katznelson.Expressions
end
