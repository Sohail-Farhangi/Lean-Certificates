module

public import PCoeff.WingQuality
public import PCoeff.IslandRamp

/-! # Guaranteed growth at the beginning of every admissible overlap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

theorem as_chain (Y : ℤ → Box S) (s : ℤ) (m : ℕ) :
    Gate.chain (fun j ↦ op S (Y (s+j))) m = prod Y s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Gate.chain_step,ih,prod_add]
    simp [prod,clip,word,multiply]

theorem ramp (h : W.Joined Y) (ht : 0 < T) (Q : ℕ → ℕ) :
    Islands.Ramp (op S ∘ Y) Q (T/4) := by
  filter_upwards [eventually_ge_atTop (2*W.N+2)] with m hm i hi
  refine ⟨m/2,by omega,?_⟩
  simp only [Function.comp_apply,as_chain]
  have hs : Ordinary (-(Q i:ℤ)) (m/2) := .inl (by omega)
  apply le_trans _ (W.quality h hs (by omega)).1.le
  apply Real.exp_le_exp.mpr
  have hx : (m:ℝ) ≤ 4*((m/2:ℕ):ℝ) := by exact_mod_cast (show m ≤ 4*(m/2) by omega)
  linarith only [mul_le_mul_of_nonneg_left hx ht.le]

end Wings

end Thread

end PMix.Fixed
