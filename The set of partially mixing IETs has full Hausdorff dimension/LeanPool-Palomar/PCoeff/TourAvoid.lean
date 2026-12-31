module

public import PCoeff.TourDetect

/-! # Avoiding a hyperplane by an entire positive cylinder -/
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

variable {F : (Fin k → ℝ) →ₗ[ℝ] ℝ}


theorem avoid_eval (h : F (atom b) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ i, 0 < F (atom b) * (F (atom i) + n * F (atom b)) := by
  rw [eventually_all]
  intro i
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (-(F (atom b)*F (atom i)) / (F (atom b))^2))
  filter_upwards [ht] with n hn
  linarith [(div_lt_iff₀ (sq_pos_of_ne_zero h)).mp hn]

theorem Axis.avoid_one (h : Axis p a b A B) (hh : F (atom b) ≠ 0) :
    ∃ l, Walk p l p ∧ ∀ x : Fin k → ℝ, (∀ i, 0 < x i) → F (product ℝ l *ᵥ x) ≠ 0 := by
  obtain ⟨n,hn⟩ := (avoid_eval hh).exists
  obtain ⟨l,h₁,h₂⟩ := h.top_power n
  have he := h.1.2.1
  rw [h.2.2.2] at he
  obtain ⟨hb,hm⟩ := List.nodup_cons.mp he
  have H (i : Fin k) : 0 < F (atom b) * F (product ℝ l *ᵥ atom i) := by
    rw [h₂,coef hm,map_add,map_smul,smul_eq_mul]
    by_cases hj : i = b
    · subst i
      simpa [hb] using mul_self_pos.mpr hh
    have ht := (h.1.2.2 i).2
    rw [h.2.2.2] at ht
    simpa [((List.mem_cons.mp ht).resolve_left hj)] using hn i
  refine ⟨l,h₁,fun x hx ↦ ?_⟩
  let G := F.comp (Matrix.toLin' (product ℝ l))
  have hn' : 0 < F (atom b) * G x := by
    rw [← expand_atom x,map_sum,Finset.mul_sum]
    apply Finset.sum_pos _ ⟨b,Finset.mem_univ _⟩
    intro i _
    rw [map_smul,smul_eq_mul,mul_left_comm]
    exact mul_pos (hx i) (H i)
  exact right_ne_zero_of_mul (ne_of_gt hn')

end Order

end PMix.Fixed
