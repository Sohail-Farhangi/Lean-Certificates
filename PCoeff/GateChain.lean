module

public import PCoeff.GateScreen

/-! # Products along a prescribed finite orbit segment -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


variable {F : ℕ → Square k} {H : ℕ → Row k} {e : ℕ}

theorem chain_step (F : ℕ → Square k) (n : ℕ) :
    chain F (n+1) = chain F n * F n := by
  simp [chain,word,multiply]

theorem propagate (h : ∀ i < n, H (e+i+1) = H (e+i) ᵥ* F i) :
    H (e+n) = H e ᵥ* chain F n := by
  induction n with
  | zero => simp [chain,multiply,word]
  | succ n ih =>
    rw [← Nat.add_assoc,h n (by omega),ih (fun i hi ↦ h i (by omega)),
      chain_step,vecMul_vecMul]

theorem chain_adm (h : ∀ i < n, Admissible δ (F i)) : Admissible δ (chain F n) := by
  induction n with
  | zero =>
    simpa [chain,multiply,word] using (Admissible.one (k:=k) (δ:=δ))
  | succ n ih =>
    rw [chain_step]
    exact (ih (fun i hi ↦ h i (by omega))).mul (h n (by omega))

theorem chain_big [NeZero k] (h : ∀ i < n, Admissible δ (F i)) : 0 < size (chain F n) :=
  Finset.sum_pos (fun i _ ↦ zero_lt_one.trans_le ((chain_adm h).grows i)) Finset.univ_nonempty

end PMix.Window.Gate
