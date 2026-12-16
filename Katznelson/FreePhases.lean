module
public import Katznelson.TinyFrequency
public import NilBohr.AlweissWeightedCircleTower

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open SizeFunction PolynomialRounding WeightedMatrices ReverseModels

/-- Uniform rank bound for bounded families. For each family the same
real subspace works for every open target it meets, at any tolerance. -/
theorem free_phases (k : ℕ) :
    ∃ D : ℕ, ∀ (N : ℕ) (η : ℝ), 0 < η →
      ∃ θ : Torus N, ‖θ‖ ≤ η ∧
      ∀ m : ℕ, m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
      ∃ L : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ ((Fin N → ℝ) ⧸ L) ≤ D ∧
      ∀ O : Set (Torus N), IsOpen O → (∃ u ∈ L, (fun i => (u i : UnitAddCircle)) ∈ O) →
      ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, (0 < d ∧ d • θ ∈ O) ∧
        ∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < ε := by
  obtain ⟨D,hD⟩ := weighted_circle_tower (k * (k + 1) * (k + 1))
  refine ⟨D,fun N η hη => ?_⟩
  obtain ⟨t,rfl,ht,hind⟩ := tiny_frequency hη N
  refine ⟨torusPoint t.len t.freq,?_,fun m hmk P hP => ?_⟩
  · apply (pi_norm_le_iff_of_nonneg hη.le).mpr
    intro i
    rw [torusPoint,UnitAddCircle.norm_eq]
    exact (round_le _ 0).trans (by simpa using (ht i i.isLt).le)
  obtain ⟨n, hn, a, B, ha, hb, hB, hdec⟩ := bounded_decoder (D := k) P
    (fun i => (degree_le_complexity (P i)).trans (hP i))
  have hm : m * (k + 1) * (k + 1) ≤ k * (k + 1) * (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmk)
  obtain ⟨r, X, τ, hc, hmtr, T, hr, hT, x, F, hF, hvalue⟩ :=
    hD n (hn.trans hm) a ha (fun i => (hb i).trans hm) B hB
  obtain ⟨Z, τ', hc', ht', R, g, hg, z, hz⟩ := hT.minimal_model x
  have hval (d : ℕ) : (F ∘ g) (R^[d] z) = size (dilate a (d : ℝ) B) := by
    rw [Function.comp_apply, hg.intertwines.iterate_right, hz, hvalue]
  have hzero : (F ∘ g) z = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B hB,
      NilSystems.size_one] using hval 0
  obtain ⟨H, π, hH, hπ, hfactor, hfiber⟩ :=
    joint_fiber R hg.minimal (torusPoint t.len t.freq) z
  obtain ⟨W,hw,he⟩ := hT.spectrum hg z hind
  have hr' : Module.finrank ℝ W ≤ D := by simpa [emptyPrefix] using hw.trans (Nat.add_le_add_left hr _)
  have hs (w : Fin t.len → ℤ) (hb' : ∀ b ∈ H, ∑ j, w j • b j = 0) :
      (fun j => (w j : ℝ)) ∈ W := by
    obtain ⟨f,hf⟩ := row_eigen H hπ hfactor w hb'
    exact he w f hf
  obtain ⟨L,hL,hsub⟩ := subspace_from_span H hH W hr' hs
  refine ⟨L,hL,?_⟩
  rintro O hO ⟨u,hu,ho⟩ ε hε
  let U := (F ∘ g) ⁻¹' Set.Iio ((min (1/2) ε)^2)
  have hU : IsOpen U := isOpen_Iio.preimage (hF.comp hg.cont)
  have hm' : z ∈ U := show (F ∘ g) z < (min (1/2) ε)^2 by rw [hzero]; positivity
  obtain ⟨_,⟨h1,h2⟩,d,rfl⟩ :=
    mem_closure_iff.mp (hfiber _ (hsub u hu)) _ (hU.prod hO) ⟨hm',ho⟩
  refine ⟨d+1,⟨Nat.succ_pos _,h2⟩,hdec _ (Nat.succ_pos _) ε hε ?_⟩
  rw [← hval]
  exact h1

end NilBohr.Alweiss
end
