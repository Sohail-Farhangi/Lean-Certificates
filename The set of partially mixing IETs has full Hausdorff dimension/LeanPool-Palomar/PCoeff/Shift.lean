module

public import PCoeff.WordCover
public import PCoeff.WordUpper

/-! # Shifting the word exponent on a restricted set -/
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


theorem shift (hp : p ∈ Icc G.a G.b) (hq : q ∈ Icc G.a G.b)
    {E F : Set (Word ι n)} {L : ℝ} (h : E ⊆ F)
    (hb : ∀ w ∈ E, (q-p)*G.roof n w ≤ L) :
    G.mass E p ≤ G.mass F q * exp L := by
  unfold mass
  rw [← tsum_mul_right]
  apply (G.sums hp E).tsum_le_tsum _ ((G.sums hq F).mul_right _)
  intro w
  by_cases hw : w ∈ E
  · simp only [term,indicator_of_mem hw,indicator_of_mem (h hw),wt,← exp_add,exp_le_exp]
    linarith only [hb w hw]
  rw [show G.term E p w = 0 by simp [term,hw]]
  exact mul_nonneg (G.term_nn _ _ _) (exp_pos _).le

theorem sum_zero (p : ℝ) :
    G.mass (Set.univ : Set (Word ι 0)) p = 1 := by
  let w : Word ι 0 := Fin.elim0
  have h : ∀ v : Word ι 0, v ≠ w → G.term univ p v = 0 :=
    fun v h ↦ (h (Subsingleton.elim _ _)).elim
  rw [mass,tsum_eq_single w h]
  simp [term,wt,G.unit]

def crude := G.K * G.mass (Set.univ : Set (Word ι 1)) G.a

theorem crude_nn : 0 ≤ G.crude := mul_nonneg (zero_le_one.trans G.K_ge) (G.mass_nn _ _)

theorem crude_bound (n : ℕ) :
    G.mass (Set.univ : Set (Word ι n)) G.a ≤ exp (n*G.crude) := by
  induction n with
  | zero => simp [G.sum_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,exp_add]
    refine (G.mass_upper (m := n) (n := 1) (E := univ) (F := univ)
      (left_mem_Icc.mpr G.ab.le) (fun _ _ _ ↦ ⟨trivial,trivial⟩)).trans ?_
    rw [mul_comm G.K,mul_assoc]
    exact mul_le_mul ih (show G.crude ≤ exp G.crude by
      linarith [Real.add_one_le_exp G.crude]) G.crude_nn (exp_pos _).le

end Gauge
end Pressure
end PMix.Fixed
