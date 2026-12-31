module

public import PMix.Terminal

/-! # Propagating small terminal phases backwards -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tree PMix.Tower Matrix Finset
open scoped Classical Matrix
namespace PMix.Cascade

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A} {L N i : ℕ} {t : ℝ}

theorem backward {η : ℝ} (r : Regular D δ h ω) (hi : N-L ≤ i) (hi' : i ≤ N)
    (ht : ¬ fault (height A h ω) (η / D.B^L) t N) :
    ¬ fault (height A h ω) (η) t i := by
  simp only [fault,away,not_forall,not_lt] at ht ⊢
  obtain ⟨z,hz,he⟩ := ht
  let w := segment ω i (N-i)
  let M := multiply A w
  have hu : IsUnit M := (Admissible.words r.rich.adm w).unit
  have hM : Stretch (D.B^(N-i)) M := by
    simpa only [w,M,seg_len] using Stretch.words r.rich.adm D.stretch w
  have hB := D.two
  refine ⟨z ᵥ* M⁻¹,((LatticeAction.words r.lattice w).inverse hu z).mpr hz,?_⟩
  have hs : height A h ω i ᵥ* M = height A h ω N := by
    rw [show height A h ω i ᵥ* M = height A h ω (i+(N-i)) from
      (height_add A h ω i (N-i)).symm,Nat.add_sub_of_le hi']
  refine (hM.lower _).trans ?_
  rw [sub_vecMul,smul_vecMul,redo_vec _ hu,hs]
  have hle : D.B^(N-i) ≤ D.B^L := pow_le_pow_right₀ (by linarith) (by omega)
  apply (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp he

theorem backward_weight (r : Regular D δ h ω)
    (ht : ¬ fault (height A h ω) (D.η/2 / D.B^L) t N) :
    weight (fault (height A h ω) (D.η/2) t) (N-L) N = 0 := by
  unfold weight violations
  rw [filter_eq_empty_iff.mpr (fun i hi ↦ backward r (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le ht),
    card_empty,Nat.cast_zero]

end PMix.Cascade
