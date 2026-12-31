module

public import PMix.WordDistortion
public import PMix.ConeNormal
public import PMix.BranchLaw

/-! # Passing from actual projective branches to the survivor estimate -/
@[expose] public section
noncomputable section
open PMix.SectionMap MeasureTheory Set
open scoped ENNReal
namespace PMix.Tree.Branches.LinearBranches

variable {I : Type*} {k : ℕ} {S : Branches I (Fin k → ℝ)}
  {A : I → Matrix (Fin k) (Fin k) ℝ} {δ : ℝ}

theorem pos (H : S.LinearBranches A δ) (hu : 0 < coneVolume k S.base) (w : List I) :
    0 < (coneNormal S.base).real (S.U w) := by
  have hc := (H.cols_word w).col
  obtain ⟨x,hx⟩ := S.nonempty
  have hr := (mass_pos hc (H.simple hx)).trans_le (mass_le_entries hc (H.simple hx))
  have hh := H.volume_lower w hr (fun y hy ↦ mass_le_entries hc (H.simple hy))
  exact coneNormal_pos hu ((mul_pos (pow_pos (inv_pos.mpr hr) _) (coneVolume_real_pos hu)).trans_le hh)

variable [Fintype I]

def law (H : S.LinearBranches A δ) (hu : 0 < coneVolume k S.base)
    (hz : 1/2 ≤ S.Z (coneNormal S.base)) (p : I)
    (hδ : δ ≤ 1) {r : ℝ} (hr : 1 ≤ r)
    (hm : ∀ x ∈ S.base, mass (wordMatrix A [p]) x ≤ r) :
    BranchLaw S (coneNormal S.base) where
  period := p
  D := δ⁻¹ ^ k
  B := k * Real.log r
  base := coneNormal_base hu
  pos := fun i ↦ H.pos hu [i]
  coverage := hz
  distortion := fun w i ↦ coneNormal_distortion hu (H.volume_distortion w [i])
  one_le := one_le_pow₀ ((one_le_inv₀ H.positive).mpr hδ)
  periodic := by
    have hr' := zero_lt_one.trans_le hr
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hr',← inv_pow]
    exact coneNormal_lower hu (H.volume_lower _ hr' hm)
  cost := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hr)

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem lower_bound (H : S.LinearBranches A δ) (hu : 0 < coneVolume k S.base)
    (L : BranchLaw S (coneNormal S.base)) (hk : 1 ≤ k)
    {γ ξ M a : ℝ} {C₀ : ℕ} {P : ℕ → ℕ} {R : Set (ℕ × ℕ)}
    (h : Schedule.Sparse γ C₀ P R) (bad : ℕ → List I → Prop)
    (hξ : 0 ≤ ξ) (hM : 0 < M) (ha : 0 < a) (hd : S.Shrinks M a)
    (hw : (L.dictionary.marked (Schedule.forced Schedule.dyadic P R) bad).Windows (Real.exp ξ)) :
    ENNReal.ofReal (k - 1 - (ξ + Real.log (2*L.D) + L.B*γ) / a) ≤
      dimH (S.code '' (L.dictionary.marked
        (Schedule.forced Schedule.dyadic P R) bad).survivors) :=
  L.dimH_marked h bad hξ H.compact hM ha hd (coneNormalCost_pos hu)
    zero_lt_one (coneNormal_hvol hu hk) hw

end PMix.Tree.Branches.LinearBranches
