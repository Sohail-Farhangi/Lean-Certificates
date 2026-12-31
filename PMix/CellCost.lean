module

public import PMix.PolyDeriv

/-! # Cost of replacing a grid point by an arbitrary sample in its cell -/
@[expose] public section
noncomputable section
open PMix.Tower Finset
namespace PMix.Sampling

def node (G i : ℕ) := (i:ℝ)/G
def cell (G i : ℕ) := Set.Icc (node G i) (node G i + 1/G)

theorem node_mem (G i : ℕ) : node G i ∈ cell G i :=
  ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩

theorem peak_exists (G i : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :
    ∃ y ∈ cell G i, ∀ x ∈ cell G i, ‖poly S a x‖ ≤ ‖poly S a y‖ :=
  isCompact_Icc.exists_isMaxOn ⟨_,node_mem G i⟩ (continuous_poly S a).norm.continuousOn

def peak (G i : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :=
    Classical.choose (peak_exists G i S a)

theorem peak_mem (G i : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :
    peak G i S a ∈ cell G i := (Classical.choose_spec (peak_exists G i S a)).1

def amp (G i : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :=
    ‖poly S a (peak G i S a)‖

variable {G i : ℕ} {S : Finset ℕ} {a : ℕ → ℂ}

theorem le_amp (S : Finset ℕ) (a : ℕ → ℂ) {x : ℝ} (hx : x ∈ cell G i) :
    ‖poly S a x‖ ≤ amp G i S a := (Classical.choose_spec (peak_exists G i S a)).2 x hx

theorem amp_nonneg (G i : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :
    0 ≤ amp G i S a := norm_nonneg _

theorem cost (hg : 0 < G) (i : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :
    amp G i S a ^ 2 ≤ 2 * ‖poly S a (node G i)‖ ^ 2 +
      (1/2 : ℝ) * amp G i S (damp G a) ^ 2 := by
  let B := amp G i S (damp G a)
  have hb : 0 ≤ B := amp_nonneg _ _ _ _
  let x := peak G i S a
  have hx : x ∈ cell G i := peak_mem _ _ _ _
  have he : ∀ y ∈ cell G i, ‖(G:ℂ)/2 * poly S (damp G a) y‖ ≤ G/2 * B := by
    intro y hy
    rw [norm_mul,norm_div,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by simp]
    exact mul_le_mul_of_nonneg_left (le_amp _ _ hy) (by positivity)
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (poly_deriv hg S a y).hasDerivWithinAt) he (node_mem G i) hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1)] at hh
  have hu : x-node G i ≤ 1/G := by linarith only [hx.2]
  have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ G/2*B by positivity)
  rw [show G/2*B*(1/G) = B/2 by field_simp] at hm
  let v := ‖poly S a (node G i)‖
  have hle : amp G i S a ≤ v + B/2 := by
    have h₀ := norm_le_norm_sub_add (poly S a x) (poly S a (node G i))
    exact h₀.trans (by rw [add_comm]; exact add_le_add le_rfl (hh.trans hm))
  linarith only [pow_le_pow_left₀ (amp_nonneg _ _ _ _) hle 2,sq_nonneg (v-B/2)]

end PMix.Sampling
