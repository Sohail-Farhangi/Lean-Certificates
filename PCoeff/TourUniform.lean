module

public import PCoeff.TourDistinct

/-! # Uniformly isolating all directed endpoint differences -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}


theorem distinct_on {S : Set (Fin k → ℝ)} (hc : IsCompact S) (hn : S.Nonempty)
    (hh : ∀ x ∈ S, (∀ i, 0 < x i) ∧ privateWidth p b x) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x ∈ S, Distinct p b x d := by
  have h₁ : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, ∀ x ∈ S, d ≤ x i :=
    eventually_all.mpr fun i ↦ uniform_positive hc hn _ (continuous_apply i) fun x hx ↦
      (hh x hx).1 i
  have h₂ := uniform_positive hc hn (fun x ↦ x b - readFlag p.top b x)
    ((continuous_apply b).sub (readFlag p.top b).continuous_of_finiteDimensional)
    (fun x hx ↦ sub_pos.mpr (hh x hx).2.1)
  have h₃ : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i j a c, ∀ x ∈ S, i ≠ j →
      |diff p i j x - diff p a c x| < d → i = a ∧ j = c := by
    simp only [eventually_all]
    intro i j a c
    by_cases h : i = a ∧ j = c
    · exact Eventually.of_forall fun _ _ _ _ _ ↦ h
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ hne ↦ (hne hij).elim
    have ht := uniform_positive hc hn (fun x ↦ |diff p i j x - diff p a c x|)
      (((diff p i j).continuous_of_finiteDimensional.sub
        (diff p a c).continuous_of_finiteDimensional).abs)
      fun x hx ↦ abs_pos.mpr (sub_ne_zero.mpr fun he ↦ h ((hh x hx).2.2 _ _ _ _ hij he))
    filter_upwards [ht] with d hd
    exact fun x hx _ he ↦ False.elim (not_lt_of_ge (hd x hx) he)
  filter_upwards [h₁,h₂,h₃] with d hd he hf
  refine fun x hx ↦ ⟨fun i ↦ hd i x hx,?_,fun i j a c ↦ hf i j a c x hx⟩
  rw [add_comm]
  exact le_sub_iff_add_le.mp (he x hx)

end Order

end PMix.Fixed
