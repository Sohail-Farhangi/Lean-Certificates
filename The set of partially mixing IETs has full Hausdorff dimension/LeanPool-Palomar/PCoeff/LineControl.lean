module

public import PCoeff.LineMiss

/-! # One-sided control of each missing width and its exact dilation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}

open PMix.Fixed.Clock.Score
variable {D : Finset (List (Fin k))}


theorem miss_lip (hp : Standard p) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (hL : L.length+1 ≤ fee p) (i : Fin k) :
    miss p v L i y - miss p v L i x ≤ ((1+rate p N:ℕ):ℝ) * ‖y-x‖ := by
  obtain ⟨F,hf,hx,hg⟩ := upper_support hp hx hn hL i
  rw [hx]
  exact (sub_le_sub (hg y hy) le_rfl).trans ((le_abs_self _).trans (hf.lip y x))

theorem miss_scale (hp : Standard p) (hx : ∀ i, 0 < x i) (ht : 0 < t)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (hL : L.length+1 ≤ fee p) (i : Fin k) :
    miss p v L i (t • x) = t * miss p v L i x := by
  rw [miss,miss,shareAt,shareAt]
  let D := (finite_eligible hp v).toFinset
  have hd : ∀ w, w ∈ D ↔ w ∈ eligible p v := fun _ ↦ Set.Finite.mem_toFinset _
  rw [total_gain (x:=t • x) hp (fun i ↦ mul_pos ht (hx i)) hd,total_gain hp hx hd,Pi.smul_apply,
    smul_eq_mul,mul_sub,mul_sum]
  congr 1
  exact sum_congr rfl fun w hw ↦ (gains p hL i (hn w ((hd w).mp hw))).scale t ht x

end Pencil

end PMix.Fixed
