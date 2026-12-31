module

public import PCoeff.UniformGeometric
public import PCoeff.TollZero

/-! # A top-exponent band estimate suffices on a whole strip -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


variable {X : Type*} {W : ℝ → Window ι X}

def Thin (G : Gauge ι) (W : ℝ → Window ι X) :=
  (∀ n w, ∀ᶠ u in 𝓝[>] (0:ℝ), w ∈ (W u).safe n) ∧
  ∃ C r : ℝ, 0 ≤ C ∧ r ∈ Ioo (0:ℝ) 1 ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
    ∀ j, G.mass ((W u).bad j) G.b ≤ C*r^j

theorem thin_toll (h : G.Thin W) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ t ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ j, G.toll (W u).bad (G.b-σ) j ≤ ε*t^j := by
  obtain ⟨hs,C,r,hC,hr,h⟩ := h
  have hlim : Tendsto (fun σ ↦ r*exp (2*((G.b-(G.b-σ))*G.cap))) (𝓝[>] (0:ℝ)) (𝓝 r) := by
    have hi : Continuous (fun σ : ℝ ↦ r*exp (2*((G.b-(G.b-σ))*G.cap))) := by fun_prop
    simpa [ContinuousWithinAt] using hi.continuousWithinAt (s:=Ioi 0) (x:=0)
  have hd := half_pos (sub_pos.mpr G.ab)
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds hr.2),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with σ hσ ht hδ
  have hp : G.b-σ ∈ Icc G.a G.b := by
    rw [mem_Ioi] at hσ
    change σ < _ at hδ
    constructor <;> linarith only [hσ,hδ,hd]
  have hh : (G.b-G.a)/2 ≤ G.b-σ-G.a := by
    change σ < _ at hδ
    linarith only [hδ]
  let d := (G.b-(G.b-σ))*G.cap
  have hs' : max (r*exp (2*d)) (exp (-1)) ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_max_of_lt_right (exp_pos _),max_lt ht (exp_lt_one_iff.mpr (by norm_num))⟩
  refine geometric_uniform (C:=2 * G.K * (C*exp d+1)) hs' ?_ (G.toll_zero hp hs)
  filter_upwards [h] with u hu j
  rw [toll,mul_assoc (2 * G.K)]
  exact mul_le_mul_of_nonneg_left (G.carry hp hh hr.1 hC _ (hu j))
    (mul_nonneg (by norm_num) (zero_le_one.trans G.K_ge))

end Gauge
end Pressure
end PMix.Fixed
