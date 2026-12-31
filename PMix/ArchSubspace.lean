module

public import PMix.Heights
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # From normalized projective estimates to the integral version (§3)
The implication below separates a precise external input (the normalized
archimedean specialization with empty finite set) from its application.
-/
@[expose] public section
noncomputable section
open NumberField Height Matrix
open scoped Matrix
namespace PMix.Arithmetic

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def archProduct (L : InfinitePlace K → Fin n → Fin n → K) (x : Fin n → K) : ℝ :=
  ∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x)) ^ w.mult

def normalizedProduct (L : InfinitePlace K → Fin n → Fin n → K) (x : Fin n → K) : ℝ :=
  ∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult

theorem normalized_eq (L : InfinitePlace K → Fin n → Fin n → K) (x : Fin n → K) :
    normalizedProduct L x = archProduct L x / arch x ^ n := by
  simp only [normalizedProduct, archProduct, arch, div_pow, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]

theorem normalized_bound [NeZero n] (L : InfinitePlace K → Fin n → Fin n → K)
    {x : Fin n → K} (hx : x ≠ 0) (hi : ∀ i, IsIntegral ℤ (x i))
    {ε : ℝ} (hε : 0 < ε) (h : archProduct L x ≤ (enlarged x) ^ (-ε)) :
    normalizedProduct L x ≤ mulHeight x ^ (-((n : ℝ) + ε)) := by
  have hm := mulHeight_pos x
  have ha := height_le_arch hx hi
  have ht := ha.trans (arch_le_enlarged x)
  have h₁ := Real.rpow_le_rpow_of_nonpos hm ht (neg_nonpos.mpr hε.le)
  rw [normalized_eq, add_comm, neg_add, Real.rpow_add hm, Real.rpow_neg hm.le,
    Real.rpow_neg hm.le, Real.rpow_natCast, ← div_eq_mul_inv, ← Real.rpow_neg hm.le]
  exact div_le_div₀ (by positivity) (h.trans h₁) (by positivity) (pow_le_pow_left₀ hm.le ha n)

/-- Normalized, empty-finite-set version of the number-field Subspace Theorem.
No proof of this external input is asserted here. -/
def NormalizedSubspace (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ L : InfinitePlace K → Fin n → Fin n → K,
    (∀ w, LinearIndependent K (L w)) → ∀ {ε : ℝ}, 0 < ε →
    ∃ T : Finset (Submodule K (Fin n → K)), (∀ V ∈ T, V ≠ ⊤) ∧ ∀ x : Fin n → K,
      x ≠ 0 → normalizedProduct L x ≤ mulHeight x ^ (-((n : ℝ) + ε)) → ∃ V ∈ T, x ∈ V

theorem integral_subspace (H : NormalizedSubspace K) (hn : 2 ≤ n)
    (L : InfinitePlace K → Fin n → Fin n → K)
    (hl : ∀ w, LinearIndependent K (L w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (Fin n → K)), (∀ V ∈ T, V ≠ ⊤) ∧ ∀ x : Fin n → K,
      x ≠ 0 → (∀ i, IsIntegral ℤ (x i)) → archProduct L x ≤ enlarged x ^ (-ε) →
        ∃ V ∈ T, x ∈ V := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨T,hT,h⟩ := H hn L hl hε
  exact ⟨T, hT, fun x hx hi hsmall ↦ h x hx (normalized_bound L hx hi hε hsmall)⟩

end PMix.Arithmetic
