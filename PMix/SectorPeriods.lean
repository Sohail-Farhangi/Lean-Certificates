module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Accumulation of integral combinations of planar periods -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Filter Topology
variable {k : ℕ}

theorem relation (hk : 2 < k) (v : Fin k → ℝ × ℝ) :
    ∃ c : Fin k → ℝ, (∑ i, c i • v i) = 0 ∧ ∃ j, c j = 1 := by
  have hn : ¬LinearIndependent ℝ v := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_prod,Module.finrank_self] at hh
    exact hk.not_ge hh
  obtain ⟨b,hb,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨fun i ↦ (b j)⁻¹ * b i,?_,j,inv_mul_cancel₀ hj⟩
  simp only [mul_smul,← Finset.smul_sum,hb,smul_zero]

theorem period_subsequence (hk : 2 < k) (v : Fin k → ℝ × ℝ) :
    ∃ (z : ℕ → Fin k → ℤ) (p : ℝ × ℝ), Function.Injective z ∧
      Tendsto (fun n ↦ ∑ i, z n i • v i) atTop (𝓝 p) := by
  obtain ⟨c,hc,j,hj⟩ := relation hk v
  let w (n : ℕ) (i : Fin k) := ⌊(n:ℝ) * c i⌋
  let f (n : ℕ) (i : Fin k) := Int.fract ((n:ℝ) * c i)
  have hi : Function.Injective w := by
    intro n m h
    simpa [w,hj] using congrFun h j
  have hf (n : ℕ) : f n ∈ Set.Icc (0 : Fin k → ℝ) 1 :=
    ⟨fun i ↦ Int.fract_nonneg _,fun i ↦ (Int.fract_lt_one _).le⟩
  obtain ⟨b,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hf
  let F (u : Fin k → ℝ) := -(∑ i, u i • v i)
  have hF : Continuous F := by unfold F; fun_prop
  refine ⟨w ∘ φ,F b,hi.comp hφ.injective,?_⟩
  have hw (n : ℕ) : (∑ i, w n i • v i) = F (f n) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i, ((n:ℝ) * c i) • v i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Int.cast_smul_eq_zsmul ℝ,← add_smul]
        exact congrArg (fun a : ℝ ↦ a • v i) (Int.floor_add_fract _)
      _ = 0 := by simp only [mul_smul,← Finset.smul_sum,hc,smul_zero]
  simp only [Function.comp_apply,hw]
  exact (hF.tendsto _).comp ht

end PMix.Sectors
