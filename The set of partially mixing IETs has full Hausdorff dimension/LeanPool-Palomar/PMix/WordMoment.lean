module

public import PMix.Trials
public import PMix.NegativeMoment

/-! # Exponential moment from a drift estimate on finite words -/
@[expose] public section
noncomputable section
open PMix.NegativeMoment
namespace PMix.Tree.Trials

variable {ι : Type*} [Fintype ι] (P : Trials ι) {a B θ : ℝ} {j n : ℕ}

theorem exp_bound (f : List ι → ℝ) (hb : ∀ w, w.length = n → |f w| ≤ B)
    (hm : a ≤ P.ev j n f) (ht : 0 ≤ θ) (hs : θ ≤ cutoff a B) :
    P.ev j n (fun w ↦ Real.exp (-θ * f w)) ≤ factor a θ := by
  have he := P.mono (j := j) (n := n)
    (f := fun w ↦ Real.exp (-θ * f w)) (g := fun w ↦ (1 + θ*a/2) + (-θ) * f w) (by
      intro w hw
      simpa only [neg_mul,sub_eq_add_neg] using taylor ht hs (hb w hw))
  rw [P.add,P.const,P.scale] at he
  exact he.trans (by unfold factor; linarith only [mul_le_mul_of_nonneg_left hm ht])

theorem nonneg_ev {f : List ι → ℝ} (hf : ∀ w, w.length = n → 0 ≤ f w) :
    0 ≤ P.ev j n f :=
  (P.const j n 0).symm.le.trans (P.mono hf)

end PMix.Tree.Trials
