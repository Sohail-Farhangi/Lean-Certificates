module

public import PMix.StripComplete

/-! # A uniform mesh with no assumptions on the individual roof lengths -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Reversal.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}

namespace Screen
variable {x : ℝ}


def lo (N r : ℕ) : ℝ := r/(N:ℝ)
def hi (N r : ℕ) : ℝ := ((r:ℝ)+1)/(N:ℝ)
def which (N : ℕ) (x : ℝ) := ⌊(N:ℝ)*x⌋₊

theorem bin (hN : 0 < N) (hx : 0 ≤ x) :
    x ∈ Ico (lo N r) (hi N r) ↔ which N x = r := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [lo,hi,mem_Ico,div_le_iff₀ hn,lt_div_iff₀ hn,mul_comm x,which,
    Nat.floor_eq_iff (mul_nonneg hn.le hx)]

theorem lo_lim (hx : 0 < x) :
    Tendsto (fun N ↦ lo N (which N x)) atTop (𝓝 x) := by
  simp only [lo,which,div_eq_inv_mul]
  exact lower_tendsto tendsto_natCast_atTop_atTop tendsto_const_nhds hx

theorem hi_lim (hx : 0 < x) :
    Tendsto (fun N ↦ hi N (which N x)) atTop (𝓝 x) := by
  have h := (lo_lim hx).add
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [add_zero] at h
  simpa only [lo,hi,add_div,one_div,Pi.inv_apply] using h

theorem included (hx : 0 < x) :
    ∀ᶠ N in atTop, which N x < N*N := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop x)] with N hN
  change x < (N:ℝ) at hN
  rw [which,Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx.le),Nat.cast_mul]
  exact mul_lt_mul_of_pos_left hN (hx.trans hN)

abbrev Patch (n : ℕ) := (Fin (n+2) × Fin (n+2)) × ℕ

def book (u : U.states ω) (N : ℕ) : Finset (Patch n) :=
  (Finset.univ.product (Finset.range (N*N))).filter fun i ↦ hi N i.2 < u.val.1.2 i.1.1

def weight (u : U.states ω) (N : ℕ) (i : Patch n) :=
  tintLimit u i.1.1 i.1.2 N (lo N i.2) (hi N i.2)

def cover (u : U.states ω) (N : ℕ) (q : Graph) :=
  ∑ i ∈ book u N, weight u N i q

theorem book_mem {i : Patch n} :
    i ∈ book u N ↔ i.2 < N*N ∧ hi N i.2 < u.val.1.2 i.1.1 := by
  simp [book]

end Screen
end Admitted
end PMix.Reversal.Atlas
