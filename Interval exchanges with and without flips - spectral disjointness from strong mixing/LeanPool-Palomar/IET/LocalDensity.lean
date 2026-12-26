module

public import IET.LocalTerminal

/-! # A covariant density with a strip in countably varying frames -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy Filter MeasureTheory
open scoped Topology Matrix ComplexOrder

variable {Z Γ ι β : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
  [BorelSpace Z] [TopologicalSpace.MetrizableSpace Z] [CompactSpace Z]
  [AddCommGroup Γ] [Countable Γ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Countable β]
  {η : Measure Z} {m : Measure (Phase Γ)} [IsProbabilityMeasure η] [IsProbabilityMeasure m]
  [m.IsMulLeftInvariant] {r : Z → Γ →+ ℝ} {H : ℝ}
  {S : Z ≃ᵐ Z} {T : (Z × Phase Γ) ≃ᵐ (Z × Phase Γ)}
  {A : Z × Phase Γ → Matrix ι ι ℂ} {F : ℕ → Z × Phase Γ → Matrix ι ι ℂ}

local instance : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable

theorem Cells.density (c : Cells β r S T A) (α : Type*)
    (hS : MeasurePreserving S η η) (hT : MeasurePreserving T (η.prod m) (η.prod m))
    (h0 : ∀ᵐ x ∂η.prod m, F 0 x = 1)
    (hF : ∀ n, ∀ᵐ x ∂η.prod m, F (n + 1) x = A (T^[n] x) * F n x)
    (hm : ∀ n i j, Measurable (fun x => F n x i j))
    (hH : 0 ≤ H)
    (hP : ∀ᵐ z ∂η, ∃ P : Presentation α r S T F z, P.Roofs H)
    {a : ℝ} (ha : 0 < a) (hl : ∀ n, a ≤ ∫ x, frob (F n x) ∂η.prod m) :
    ∃ J : Z × Phase Γ → Matrix ι ι ℂ,
      (∀ i j, Integrable (fun x => J x i j) (η.prod m)) ∧
      0 < η.prod m {x | J x ≠ 0} ∧
      (∀ᵐ x ∂η.prod m, (J x).PosSemidef) ∧
      (∀ᵐ x ∂η.prod m, ∀ n : ℕ, J (T^[n] x) = F n x * J x * (F n x)ᴴ) ∧
      ∀ᵐ z ∂η, ∀ t, matrixCoeff m (fun χ => J (z, χ)) t ≠ 0 → |r z t| ≤ H := by
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by unfold d; positivity
  have hinit (n : ℕ) : ∀ᵐ z ∂η, (∫ χ, frob (F n (z, χ)) ^ 2 ∂m) = d :=
    hP.mono fun _ h => (h.choose.initial n).mass h.choose.injective
  obtain ⟨hi, hs, hu⟩ := product_upper hd (fun n => frob_measurable (hm n)) hinit
  let μ := η.prod m
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hb (n : ℕ) : (∫ x, frob (F n x) ^ 2 ∂μ) ≤ d := (hu n).le
  have hT' : MeasurePreserving T.symm μ μ := MeasurePreserving.symm T hT
  let P (n : ℕ) (x : Z × Phase Γ) := F n (T.symm^[n] x)
  let f (n : ℕ) (x : Z × Phase Γ) := frob (P n x)
  let g (n : ℕ) (x : Z × Phase Γ) := f n x ^ 2
  have hf (n : ℕ) : Integrable (f n) μ := (hT'.iterate n).integrable_comp_of_integrable (hi n)
  have hg (n : ℕ) : Integrable (g n) μ := (hT'.iterate n).integrable_comp_of_integrable (hs n)
  have h₁ (n : ℕ) : a ≤ ∫ x, f n x ∂μ :=
    (hl n).trans_eq (preserving_integral (hT'.iterate n) (hi n)).symm
  have h₂ (n : ℕ) : (∫ x, g n x ∂μ) ≤ d :=
    (preserving_integral (hT'.iterate n) (hs n)).trans_le (hb n)
  have hD (i j : ι) (n : ℕ) : Integrable (fun x => pastGram T F n x i j) μ :=
    (hT'.iterate n).integrable_comp_of_integrable (gram_integrable (hm n) (hs n) i j)
  have hD' (i j : ι) (n : ℕ) : (∫ x, ‖pastGram T F n x i j‖ ∂μ) ≤ d :=
    (integral_mono (hD i j n).norm (hg n) (fun x => gram_entry (P n x) i j)).trans (h₂ n)
  obtain ⟨J, hJ⟩ := exists_matrix_ac u hD hD'
  have hD'' (i j : ι) (n : ℕ) : ∀ᵐ z ∂η, (∫ x, ‖pastGram T F n (z,x) i j‖ ∂m) ≤ d := by
    filter_upwards [terminal_mass_ae (m := m) α hS T.symm T.symm_apply_apply hP n,
      (hD i j n).prod_right_ae, (hg n).prod_right_ae] with z hz h₃ h₄
    exact (integral_mono h₃.norm h₄ (fun χ => gram_entry (P n (z,χ)) i j)).trans_eq hz
  have hc := c.covariance hJ (Ultrafilter.of_le atTop) hT hD hD'' (pastGram_step hT hF)
  refine ⟨J, fun i j => (hJ i j).density, nonzero_of_trace ?_,
    hJ.positive (fun _ => .of_forall fun _ => Matrix.posSemidef_self_mul_conjTranspose _),
    iterate_covariance hT h0 hF hc, c.strip hJ hD hD'' hH ?_⟩
  · exact hJ.trace_pos ha hf hg h₁ h₂ (fun _ => .of_forall fun _ => le_rfl)
      (fun n => .of_forall fun x => gram_trace (P n x))
  intro n
  filter_upwards [terminal_ae α hS T.symm T.symm_apply_apply hP n, hP] with z hz ht
  exact hz.some.strip ht.choose.injective

end IET.Mass
end
