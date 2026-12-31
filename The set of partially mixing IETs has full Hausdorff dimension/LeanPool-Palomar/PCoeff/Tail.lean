module

public import PCoeff.Shift

/-! # An exponentially negligible tail at every nearby exponent -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


def cap := (G.crude + 1) / ((G.b-G.a)/2)
def long (c : ℝ) (n : ℕ) : Set (Word ι n) := {w | c*n ≤ G.roof n w}
def short (c : ℝ) (n : ℕ) : Set (Word ι n) := {w | G.roof n w ≤ c*n}

theorem cap_pos : 0 < G.cap :=
  div_pos (add_pos_of_nonneg_of_pos G.crude_nn zero_lt_one) (half_pos (sub_pos.mpr G.ab))

theorem tail (hp : p ∈ Icc G.a G.b) (hh : (G.b-G.a)/2 ≤ p-G.a) (n : ℕ) :
    G.mass (G.long G.cap n) p ≤ exp (-(n:ℝ)) := by
  have ha : (G.b-G.a)/2 * G.cap = G.crude + 1 :=
    mul_div_cancel₀ _ (half_pos (sub_pos.mpr G.ab)).ne'
  have h : ∀ w ∈ G.long G.cap n, (G.a-p)*G.roof n w ≤ -((G.crude+1)*n) := by
    intro w hw
    have hi : G.cap*n ≤ G.roof n w := hw
    have hj := mul_le_mul hh hi (mul_nonneg G.cap_pos.le (Nat.cast_nonneg _))
      (sub_nonneg.mpr hp.1)
    rw [← mul_assoc,ha] at hj
    linarith only [hj]
  refine (G.shift hp (left_mem_Icc.mpr G.ab.le) (subset_univ _) h).trans ?_
  refine (mul_le_mul_of_nonneg_right (G.crude_bound n) (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply le_of_eq
  ring_nf

theorem fast_part (hp : p ∈ Icc G.a G.b) (hh : (G.b-G.a)/2 ≤ p-G.a)
    (E : Set (Word ι n)) :
    G.mass E p ≤ G.mass E G.b * exp ((G.b-p)*(G.cap*n)) + exp (-(n:ℝ)) := by
  have h : E ⊆ (E ∩ G.short G.cap n) ∪ G.long G.cap n :=
    fun w hw ↦ (le_total (G.roof n w) (G.cap*n)).imp (fun h ↦ ⟨hw,h⟩) id
  refine (G.mass_subset hp h).trans ((G.mass_union hp _ _).trans ?_)
  refine add_le_add (G.shift hp (right_mem_Icc.mpr G.ab.le) inter_subset_left ?_) (G.tail hp hh n)
  exact fun _ hw ↦ mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.mpr hp.2)

end Gauge
end Pressure
end PMix.Fixed
