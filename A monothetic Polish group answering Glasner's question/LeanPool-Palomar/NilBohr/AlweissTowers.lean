module

public import NilBohr.AlweissRow
public import NilBohr.AlweissSpectrum

/-! # The recurrence construction from bounded circle towers -/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

open SizeFunction PolynomialRounding WeightedMatrices ReverseModels

def TowerModels : Prop :=
  ∀ V : ℕ, ∃ D : ℕ, ∀ n : ℕ, n ≤ V → ∀ a : Fin n → ℕ, StrictMono a →
    (∀ i, a i ≤ V) → ∀ B : Matrix (Fin n) (Fin n) ℝ, UnitUpper B →
    ∃ (k : ℕ) (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (T : X ≃ₜ X), k ≤ D ∧ CircleTower k X T ∧
        ∃ (x : X) (F : X → ℝ), Continuous F ∧ ∀ d : ℕ, F (T^[d] x) = size (dilate a (d : ℝ) B)

/-- The scalar size observable is needed only along one orbit, so it
suffices to pass to a minimal subsystem through that orbit's basepoint. -/
theorem graph_of_towers (hmodel : TowerModels) :
    GraphInput := by
  intro s k
  obtain ⟨D, hD⟩ := hmodel (k * (k + 1) * (k + 1))
  refine ⟨s.len + D, ?_⟩
  intro L
  obtain ⟨t, hst, hlen, hind⟩ := independent_extension s (s.len + D + L)
  refine ⟨t, hst, ?_⟩
  intro m _ hmk P hP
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
  have hspec : SpectrumBound R (torusPoint t.len t.freq) (s.len + D) :=
    ⟨W,hw.trans (Nat.add_le_add_left hr _),he⟩
  obtain ⟨G, hfree, hcount, hgraph⟩ := hspec.graph H hH hπ hfactor
  refine ⟨G, hfree, by omega, ?_⟩
  intro y hy ε hε
  have hδ : 0 < (min (1/2) ε)^2 := by positivity
  obtain ⟨d, hd, hsmall, hw⟩ :=
    approximate_fiber R (hF.comp hg.cont) hzero (hfiber _ (hgraph y hy)) hε hδ
  rw [hval] at hsmall
  exact ⟨d, hd, hdec d hd ε hε hsmall, hw⟩

end NilBohr.Alweiss
