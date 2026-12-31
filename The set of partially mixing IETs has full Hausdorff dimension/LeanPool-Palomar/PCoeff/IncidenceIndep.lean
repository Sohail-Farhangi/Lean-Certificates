module

public import PCoeff.IncidenceVector

/-! # Persistence of independence of two tests -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}


variable {ι : Type*} {l : Filter ι} {F₁ F₂ : ι → (Space k →L[ℝ] ℝ)} {X₁ X₂ : ι → Space k}

def trim (f : Space k →L[ℝ] ℝ) (v x : Space k) := x - (f x) • v

theorem trim_lim (hf : Tendsto F₁ l (𝓝 f)) (hv : Tendsto X₁ l (𝓝 v))
    (he : ∀ᶠ i in l, F₁ i (X₁ i) = 1) (hx : f x = 0) :
    Tendsto (fun i ↦ trim (F₁ i) (X₁ i) x) l (𝓝 x) ∧
      ∀ᶠ i in l, F₁ i (trim (F₁ i) (X₁ i) x) = 0 := by
  have h := apply_lim hf (tendsto_const_nhds (x := x))
  refine ⟨?_,?_⟩
  · simpa only [trim,hx,zero_smul,sub_zero] using
      (tendsto_const_nhds (x := x)).sub (h.smul hv)
  filter_upwards [he] with i hi
  rw [trim,map_sub,map_smul,hi,smul_eq_mul,mul_one,sub_self]

def Indep (f g : Space k →L[ℝ] ℝ) :=
  ∃ v w, f v ≠ 0 ∧ f w = 0 ∧ g w ≠ 0

theorem Indep.stable (h : Indep f g) (hf : Tendsto F₁ l (𝓝 f)) (hg : Tendsto F₂ l (𝓝 g)) :
    ∃ M, ∀ᶠ i in l, Cross (F₁ i) (F₂ i) M := by
  obtain ⟨v,w,hv,hw,hg'⟩ := h
  obtain ⟨h₁,e₁⟩ := unit_lim hf tendsto_const_nhds hv
  obtain ⟨h₂,e₂⟩ := trim_lim hf h₁ e₁ hw
  obtain ⟨h₃,e₃⟩ := unit_lim hg h₂ hg'
  let M := ‖f‖+‖g‖+‖normalize f v‖+‖normalize g w‖+1
  refine ⟨M,?_⟩
  have hh : ‖f‖ < M ∧ ‖g‖ < M ∧ ‖normalize f v‖ < M ∧ ‖normalize g w‖ < M := by
    unfold M
    split_ands <;> linarith [norm_nonneg f,norm_nonneg g,norm_nonneg (normalize f v),
      norm_nonneg (normalize g w)]
  filter_upwards [e₁,e₂,e₃,hf.norm.eventually_lt_const hh.1,hg.norm.eventually_lt_const hh.2.1,
    h₁.norm.eventually_lt_const hh.2.2.1,h₃.norm.eventually_lt_const hh.2.2.2]
    with i h₄ h₅ h₆ ha hb hc hd
  refine ⟨ha.le,hb.le,⟨_,h₄,hc.le⟩,⟨_,h₆,?_,hd.le⟩⟩
  rw [normalize,map_smul,h₅,smul_zero]

end Incidence

end PMix.Fixed
