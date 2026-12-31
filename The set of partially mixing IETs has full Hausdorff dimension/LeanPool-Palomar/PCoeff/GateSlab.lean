module

public import PCoeff.GateMinor

/-! # A rounded endpoint determines a slab of reciprocal second width -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


theorem ratio {x y : ℝ} (h : |y| ≤ |x|) :
    ∃ s : ℝ, |s| ≤ 1 ∧ y = s*x := by
  by_cases he : x = 0
  · subst x
    rw [abs_zero,abs_nonpos_iff] at h
    exact ⟨0,by norm_num,by simp [h]⟩
  exact ⟨y/x,by rw [abs_div]; exact (div_le_one (abs_pos.mpr he)).mpr h,
    (div_mul_cancel₀ _ he).symm⟩

def Slab (M : Square k) (z v : Row k) :=
  second M ≤ 2 * ‖v‖ ∧ ∀ x : Row k, ‖z - x ᵥ* M‖ ≤ 1 → |x ⬝ᵥ v| ≤ 2

theorem one_slab (h : Nonneg M) (hs : 0 < size M) {i j a b : Fin k}
    (he : |cross (M.col a) (M.col b) i j| = ‖minors M‖) (hz : |z b| ≤ |z a|) :
    ∃ v, Slab M z v := by
  obtain ⟨s,hs',he'⟩ := ratio hz
  refine ⟨_,shear_norm h hs he s,?_⟩
  intro x hx
  have hb := (abs_entry _ b).trans hx
  have ha := (abs_entry _ a).trans hx
  rw [Pi.sub_apply] at ha hb
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  change |(x ᵥ* M) b - s * (x ᵥ* M) a| ≤ _
  rw [show (x ᵥ* M) b - s * (x ᵥ* M) a =
    s*(z a - (x ᵥ* M) a) - (z b - (x ᵥ* M) b) by rw [he']; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [hb,mul_le_mul hs' ha (abs_nonneg _) zero_le_one]

theorem slab [NeZero k] (h : Nonneg M) (hs : 0 < size M) (z : Row k) :
    ∃ v, Slab M z v := by
  obtain ⟨i,j,a,b,he⟩ := minor_max M
  rcases le_total |z b| |z a| with hl|hl
  · exact one_slab h hs he hl
  have hf : cross (M.col b) (M.col a) i j = -cross (M.col a) (M.col b) i j := by
    unfold cross; ring
  exact one_slab h hs (by rw [hf,abs_neg,he]) hl

end PMix.Window.Gate
