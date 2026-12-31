module

public import PCoeff.MixedImposed
public import PCoeff.MixedCheckValue

/-! # A fixed pattern satisfies the charged-checkpoint recurrence -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Finset
namespace PMix.Window.Mixed.Run

variable {k : ℕ} {ι : Type*} [Fintype ι] {P : Trials ι} {A : ι → Square k}
  {δ : ℝ} {Q : Harness P A δ} (E : Run Q) (f : Schedule P) (b : ℕ)

def W (i : ℕ) := f.draw.ev b (Q.m*i) (E.value i)

theorem jump {i j : ℕ} (hij : i < j) (hj : j ≤ E.N) (hi : i ∉ E.J) (hh : j ∉ E.J) :
    E.W f b j ≤ E.W f b i * Real.exp (Q.C*(j-i:ℕ)) := by
  have he : Q.m*j = Q.m*i + Q.m*(j-i) := by
    rw [← Nat.mul_add,Nat.add_sub_of_le hij.le]
  rw [W,W,he]
  refine Trials.extend _ _ _ _ ?_
  intro w hw
  refine le_trans ?_ (f.draw.const (b+Q.m*i) (Q.m*(j-i)) _).le
  exact Trials.mono _ (fun _ hu ↦ E.value_gap hij hj hi hh hw hu)

theorem ordinary {i : ℕ} (hi : i+1 ≤ E.N) (hi' : i ∉ E.J) (hj : i+1 ∉ E.J)
    (hf : i ∉ chargedBlocks f b Q.m E.N) :
    E.W f b (i+1) ≤ E.W f b i * Real.exp (-Q.q) := by
  obtain ⟨hl,hr,_⟩ := untouched Q.block hi hf
  have h₁ : E.retained i := ⟨hl,by omega,hi'⟩
  have h₂ : E.retained (i+1) := ⟨by omega,hr,hj⟩
  rw [W,W,Nat.mul_succ,E.retained_value h₁,E.retained_value h₂]
  apply Trials.extend
  intro w hw
  rw [ev_untouched P Q.block hi hf]
  exact E.pile_free h₁ hw _

theorem recurrence (h₀ : 0 ∉ E.J) (h₁ : E.N ∉ E.J) :
    Costs E.N E.J (chargedBlocks f b Q.m E.N) 1 Q.q Q.C (E.W f b) := by
  refine ⟨h₀,h₁,?_,fun _ ↦ E.ordinary f b,fun _ _ hij hj hi hh _ _ ↦
    E.jump f b hij hj hi hh⟩
  simp [W,Trials.ev,value]

end PMix.Window.Mixed.Run
