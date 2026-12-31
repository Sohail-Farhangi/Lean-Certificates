module

public import PMix.Envelope
public import PMix.CellCover
public import PMix.Diffuse

/-! # Deducing the cascade hypothesis from row polynomials and the local pulse bound -/
@[expose] public section
noncomputable section
open PMix.Tower PMix.Window PMix.Wedge MeasureTheory Filter Real
namespace PMix.Sampling

variable {k : ℕ} {A : Type*} [Fintype A] {H : ℕ → Row k} {τ β c C K : ℝ}
    {ν : Measure ℝ} {p : ℕ} {F : ℝ → ℕ → A → A → ℂ}

def LocalPulse (ν : Measure ℝ) (H : ℕ → Row k) (F : ℝ → ℕ → A → A → ℂ)
    (p : ℕ) (τ c C : ℝ) : Prop :=
    ∀ s ≥ p, ∀ j ≥ s, ∀ d R : ℝ, 0 ≤ R → ∀ E : Set ℝ, MeasurableSet E →
      (∀ x ∈ E, ∀ y ∈ E, scale H (x-y) j < 1) →
      (∀ x ∈ E, d ≤ Cascade.weight (Cascade.fault H τ x) s j) →
      (∀ x ∈ E, AllRows (F x) s R) →
      ν.real E ≤ exp (-c*d) * (C * R^2)

theorem LocalPulse.grid (hp : LocalPulse ν H F p τ c C)
    (hb : 0 < β) (hb' : β ≤ 1) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hs : ∀ s ≥ p, 1 ≤ total (H s))
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Ico 0 1)
    (hf : ∀ s ≥ p, Capped (fun t ↦ F t s) (total (H s)) K) :
    Cascade.GridEstimate ν H p τ β c (C * gridCost A K (17+β⁻¹)) := by
  intro s h
  have ht := hs s h
  obtain ⟨G,hg,h₁,h₂,h₃⟩ := size_exists ht hb
  obtain ⟨R,hr,hrow,he⟩ := (hf s h).envelope hk hg (zero_lt_one.trans_le ht) h₁ h₂
  refine ⟨G,fun i ↦ cell G i,fun i ↦ C * (R i)^2,?_,?_,?_,?_,?_⟩
  · filter_upwards [hν] with x hx
    exact covered hg hx
  · exact fun _ ↦ measurableSet_Icc
  · intro i x hx y hy
    exact (mul_le_mul_of_nonneg_right (cell_diam hx hy) (zero_le_one.trans ht)).trans_lt h₃
  · rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [← Fin.sum_univ_eq_sum_range] at he
    exact he
  intro i j hj d E hE hm hd hw
  exact hp s h j hj d (R i) (hr i) E hm (fun x hx y hy ↦
    (hd x hx y hy).trans_le hb') hw (fun x hx ↦ hrow i x (hE hx))

end PMix.Sampling
