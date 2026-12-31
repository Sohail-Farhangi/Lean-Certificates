module

public import PMix.CoreLower
public import PMix.BlockPair
public import PMix.Depth

/-! # Uniformly large blocks and a fixed amount of intermediate-frequency mass -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


def Fits (p l : ℕ) : Prop := δ * total (height A h ω p) / 8 ≤ l ∧
    ∀ I, 4*l ≤ P.clock p I

theorem fits_often : ∀ᶠ p : ℕ in atTop, ∃ l, P.Fits p l := by
  have ht := (scales_top P.regular).const_mul_atTop P.regular.rich.pos
  filter_upwards [ht.eventually (eventually_ge_atTop 8)] with p hp
  change 8 ≤ δ * total (height A h ω p) at hp
  let S := δ * total (height A h ω p)
  refine ⟨⌊S/4⌋₊,?_,?_⟩
  · change S/8 ≤ _
    linarith only [Nat.lt_floor_add_one (S/4),show 8 ≤ S from hp]
  intro I
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans ?_ (P.clock_below p I)
  change _ ≤ S
  linarith only [Nat.floor_le (show 0 ≤ S/4 by linarith [show 8 ≤ S from hp])]

theorem fits_pos (hl : P.Fits p l) : 0 < l :=
  Nat.cast_pos.mp ((div_pos (mul_pos P.regular.rich.pos (P.regular.at_height p).pos)
    (by norm_num : (0:ℝ)<8)).trans_le hl.1)

theorem fits_small (hl : P.Fits p l) (I : Fin (n+2)) : l ≤ P.clock p I := by
  have := hl.2 I
  omega

theorem fits_mass (hl : P.Fits p l) (I : Fin (n+2)) :
    δ*σ/8 ≤ μ.real (P.blockSet p I l) := by
  rw [P.block_mass (P.fits_small hl I)]
  have h₁ := mul_le_mul_of_nonneg_right hl.1 ((P.level p).positive I).le
  have h₂ := mul_le_mul_of_nonneg_left ((P.level p).inside I)
    (mul_pos P.regular.rich.pos (P.regular.at_height p).pos).le
  have h₃ := mul_le_mul_of_nonneg_left ((P.level p).area_le P.norm (P.regular.at_height p))
    (mul_pos P.regular.rich.pos P.positive).le
  linarith only [h₁,h₂,h₃]

theorem core_mass (hl : P.Fits p l) (I : Fin (n+2)) :
    δ*σ/128 ≤ (P.blockLaw p I l).real (core l) := by
  have hh := core_lower _ _ _ (P.fits_pos hl) (P.block_twice (hl.2 I)) (P.filter_pair (hl.2 I))
  rw [event_energy (P.block_meas (P.fits_small hl I))] at hh
  exact le_trans (by linarith only [P.fits_mass hl I]) hh

end PMix.Reversal.Chain
