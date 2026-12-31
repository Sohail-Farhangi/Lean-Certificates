module

public import PCoeff.IncidenceIndep

/-! # Persistence of three independent directions -/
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

def Triple (B : Kernel k) (x : Space k) :=
  ∃ u v w, B x u ≠ 0 ∧ B x v = 0 ∧ B x w = 0 ∧ Indep (B.flip v) (B.flip w)

theorem Cross.larger (h : Cross f g M) (hu : M ≤ U) : Cross f g U := by
  obtain ⟨v,hv,hv'⟩ := h.main
  obtain ⟨w,hw,hw',hw''⟩ := h.other
  exact ⟨h.left.trans hu,h.right.trans hu,⟨_,hv,hv'.trans hu⟩,⟨_,hw,hw',hw''.trans hu⟩⟩

theorem Triple.stable {A : ι → Kernel k} (h : Triple B x) (hb : Tendsto A l (𝓝 B))
    (hx : Tendsto X₁ l (𝓝 x)) :
    ∃ M, ∀ᶠ i in l, ‖A i‖ ≤ M ∧ ∃ f g, Axes (A i) (X₁ i) M f g := by
  obtain ⟨u,v,w,hu,hv,hw,h⟩ := h
  have hf := kernel_lim hb hx
  obtain ⟨hu',eu⟩ := unit_lim hf tendsto_const_nhds hu
  obtain ⟨hv',ev⟩ := trim_lim hf hu' eu hv
  obtain ⟨hw',ew⟩ := trim_lim hf hu' eu hw
  obtain ⟨N,hN⟩ := h.stable (kernel_lim (flip_lim hb) hv') (kernel_lim (flip_lim hb) hw')
  let M := max N (‖B‖+‖normalize (B x) u‖+‖v‖+‖w‖+1)
  refine ⟨M,?_⟩
  have hh : ‖B‖ < M ∧ ‖normalize (B x) u‖ < M ∧ ‖v‖ < M ∧ ‖w‖ < M := by
    unfold M
    split_ands <;> apply lt_max_of_lt_right <;> linarith [norm_nonneg B,norm_nonneg v,norm_nonneg w,
      norm_nonneg (normalize (B x) u)]
  have huB : Tendsto (fun i ↦ ‖A i‖) l (𝓝 ‖B‖) := Tendsto.norm (E := Kernel k) hb
  filter_upwards [eu,ev,ew,hN,huB.eventually_lt_const hh.1,hu'.norm.eventually_lt_const hh.2.1,
    hv'.norm.eventually_lt_const hh.2.2.1,hw'.norm.eventually_lt_const hh.2.2.2]
    with i eu ev ew hi ha hb hc hd
  exact ⟨ha.le,_,_,⟨_,eu,hb.le⟩,⟨_,ev,hc.le,fun _ ↦ rfl⟩,
    ⟨_,ew,hd.le,fun _ ↦ rfl⟩,hi.larger (le_max_left _ _)⟩

end Incidence

end PMix.Fixed
