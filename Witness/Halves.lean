module
public import Witness.Rotor
/-! A Borel choice of one point of each two-point fiber. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def halve (z : C1) := wrap (rep z / 2)
@[fun_prop] theorem halve_meas : Measurable halve :=
  continuous_wrap.measurable.comp (measurable_rep.div_const _)

theorem halve_double (z : C1) : (2:ℕ) • halve z = z := by
  rw [two_smul,halve,← map_add,add_halves,rep_wrap]

theorem two_torsion (z : C1) (h : (2:ℕ) • z = 0) : z = 0 ∨ z = half := by
  rw [two_smul,← rep_wrap z,← map_add] at h
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  rw [zsmul_eq_mul,mul_one] at hn
  obtain ⟨hl,hu⟩ := rep_range z
  have h1 : (-1 : ℤ) ≤ n := by exact_mod_cast (show (-1:ℝ) ≤ n by linarith)
  have h2 : n < (1 : ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  rcases (show n = 0 ∨ n = -1 by omega) with rfl|rfl
  · left
    norm_num at hn
    rw [← rep_wrap z,show rep z = 0 by linarith,map_zero]
  · right
    norm_num at hn
    rw [← rep_wrap z,show rep z = -(1/2) by linarith,map_neg]
    exact neg_eq_iff_add_eq_zero.mpr half_twice

theorem halves {x y : C1} (h : (2:ℕ) • x = (2:ℕ) • y) : x = y ∨ x = y + half := by
  rcases two_torsion (x-y) (by rw [smul_sub,h,sub_self]) with he|he
  · exact Or.inl (sub_eq_zero.mp he)
  · exact Or.inr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

def quotient (θ : C1 → C1) (p : Square) := (p.1,(2:ℕ) • p.2 - θ p.1)
def choosePoint (θ : C1 → C1) (p : Square) : Square := (p.1,halve (p.2+θ p.1))

variable {θ : C1 → C1}

@[fun_prop] theorem quotient_meas (h : Measurable θ) : Measurable (quotient θ) := by
  unfold quotient; fun_prop

@[fun_prop] theorem choosePoint_meas (h : Measurable θ) : Measurable (choosePoint θ) := by
  unfold choosePoint; fun_prop

theorem preimages (θ : C1 → C1) (p : Square) :
    p = choosePoint θ (quotient θ p) ∨ p = H (choosePoint θ (quotient θ p)) := by
  have he : (2:ℕ) • p.2 = (2:ℕ) • (choosePoint θ (quotient θ p)).2 := by
    simp only [choosePoint,quotient,halve_double,sub_add_cancel]
  exact (halves he).imp (Prod.ext rfl) (Prod.ext rfl)

theorem quotient_half (θ : C1 → C1) (p : Square) :
    quotient θ (H p) = quotient θ p := by
  simp [H,quotient,smul_add,two_smul,half_twice]
end Witness.Torus
