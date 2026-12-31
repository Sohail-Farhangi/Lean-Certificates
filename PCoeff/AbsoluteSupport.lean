module

public import PCoeff.AbsolutePrefixes

/-! # Minimal positive supports in a fibre of the height map -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


def Within (s : Finset (Fin k)) (x : Fin k → ℝ) := ∀ i, i ∉ s → x i = 0
def Independent (p : Rows (Fin k)) (s : Finset (Fin k)) :=
  ∀ x, Within s x → height p x = 0 → x = 0
def Complete (p : Rows (Fin k)) (s : Finset (Fin k)) :=
  ∀ x, ∃ y, Within s y ∧ height p y = height p x

open scoped Classical
def active (x : Fin k → ℝ) := univ.filter fun i ↦ 0 < x i

theorem trim (hx : 0 ≤ x) (hy : Within (active x) y)
    (hn : ∃ i, 0 < y i) :
    ∃ t : ℝ, 0 ≤ x - t • y ∧ active (x - t • y) ⊂ active x := by
  obtain ⟨j,hj⟩ := hn
  obtain ⟨i,hi,he⟩ := exists_min_image (active y) (fun a ↦ x a / y a)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hi' := (mem_filter.mp hi).2
  let t := x i / y i
  have ht : 0 ≤ t := div_nonneg (hx i) hi'.le
  refine ⟨t,fun a ↦ sub_nonneg.mpr ?_,?_,?_⟩
  · by_cases ha : 0 < y a
    · exact (le_div_iff₀ ha).mp (he a (mem_filter.mpr ⟨mem_univ _,ha⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt ha)).trans (hx a)
  · intro a ha
    by_contra hn
    have hu := (mem_filter.mp ha).2
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hy a hn,mul_zero,sub_zero] at hu
    exact hn (mem_filter.mpr ⟨mem_univ _,hu⟩)
  intro h
  have ha : i ∈ active x := by
    by_contra hn
    exact hi'.ne' (hy i hn)
  have hh := (mem_filter.mp (h ha)).2
  simp [t,div_mul_cancel₀ _ hi'.ne'] at hh

end Absolute

end PMix.Fixed
