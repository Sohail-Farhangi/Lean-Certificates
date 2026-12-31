module

public import PMix.TowerPulse
public import PMix.TowerDecay

/-! # Orthogonality of floor indicators to a nontrivial eigenvector

No spectral measure is needed for this implication of the contraction.
The h_J from undoing the row normalization cancels the 1/h_J from
the orthogonal-pulse estimate. The offset of a floor inside the initial
rectangle contributes a unit phase.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped InnerProductSpace Topology
namespace PMix.Tower

variable {H A ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype A] [Fintype ι]

/-- One floor, rewritten in the columns of a later tower partition.
U denotes translation in the direction that moves the bottom to a higher
floor; the sign in the frequency must be chosen for this convention. -/
structure FloorExpansion (U : ℕ → H ≃ₗᵢ[ℂ] H) (ω : ℝ) (f : H) (P : A → ι → ℂ) where
  initial : ι
  initialHeight : ℕ
  height_pos : 0 < initialHeight
  offset : ℕ
  height : A → ℕ
  bottom : A → H
  occ : A → Finset ℕ
  pulse : ∀ J, OrthogonalPulse U (bottom J) (height J)
  area : ∀ J, (height J : ℝ) * ‖bottom J‖^2 ≤ 1
  row : ∀ J, (∑ v ∈ occ J, phase (ω*v)) =
    (height J : ℂ) * P J initial / initialHeight
  recover : f = ∑ J, ∑ v ∈ occ J, U (v+offset) (bottom J)

variable {U : ℕ → H ≃ₗᵢ[ℂ] H} {ω R : ℝ} {f e : H} {P : A → ι → ℂ}

namespace FloorExpansion
variable (L : FloorExpansion U ω f P)

theorem entry (J : A) (h : rowSize (P J) ≤ R) :
    ‖∑ v ∈ L.occ J, phase (ω*v)‖ ≤ (L.height J : ℝ) * R := by
  have h₁ := (Finset.single_le_sum (s := univ) (f := fun i ↦ ‖P J i‖)
    (fun i _ ↦ norm_nonneg _) (mem_univ L.initial)).trans h
  rw [L.row,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (by exact_mod_cast L.height_pos)).trans
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))

omit [Fintype ι] in
theorem coeff (he : EigenAt U ω e) (J : A) :
    ⟪e, ∑ v ∈ L.occ J, U (v+L.offset) (L.bottom J)⟫_ℂ =
      phase (ω * L.offset) * (∑ v ∈ L.occ J, phase (ω*v)) * ⟪e,L.bottom J⟫_ℂ := by
  rw [inner_sum,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun v _ ↦ by rw [he.coeff,Nat.cast_add,mul_add,phase_add,mul_comm (phase _)]

theorem coeff_le (he : EigenAt U ω e) (J : A) (h : rowSize (P J) ≤ R) :
    ‖⟪e, ∑ v ∈ L.occ J, U (v+L.offset) (L.bottom J)⟫_ℂ‖ ≤ R * ‖e‖ := by
  rw [L.coeff he J,norm_mul,norm_mul,norm_phase,one_mul]
  have hR := (rowSize_nonneg _).trans h
  refine (mul_le_mul_of_nonneg_right (L.entry J h) (norm_nonneg _)).trans ?_
  rw [mul_comm _ R, mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.pulse (L.pulse J) (L.area J)) hR

include L in
theorem bound (he : EigenAt U ω e) (h : ∀ J, rowSize (P J) ≤ R) :
    ‖⟪e,f⟫_ℂ‖ ≤ (Fintype.card A : ℝ) * (R * ‖e‖) := by
  rw [L.recover,inner_sum]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun J _ ↦ L.coeff_le he J (h J))).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

end FloorExpansion

theorem EigenAt.floor_orthogonal
    {F : ℕ → A → ι → ℂ} {bad : ℕ → Prop} {p K : ℕ} {τ b : ℝ}
    (he : EigenAt U ω e) (h : Factors F bad p K ω τ b)
    (hc : Tendsto (fun n ↦ violations bad 0 n) atTop atTop)
    (hi : AllRows F p 1)
    (hf : ∀ᶠ m in atTop, Nonempty (FloorExpansion U ω f (F m))) :
    ⟪e,f⟫_ℂ = 0 := by
  obtain ⟨u,hu,hm⟩ := h.decay hc zero_le_one hi
  have ht : Tendsto (fun m ↦ (Fintype.card A : ℝ) * (u m * ‖e‖)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (hu.mul_const ‖e‖).const_mul (Fintype.card A : ℝ)
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [hm,hf] with m hrow hfloor
  obtain ⟨L⟩ := hfloor
  exact L.bound he hrow

end PMix.Tower
