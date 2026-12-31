module

public import PCoeff.IncidenceTriple

/-! # Uniform three-direction hypothesis on a product neighborhood -/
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


def domain (P G H : Kernel k) (X : Set (Space k)) (a b M : ℝ) :=
  ∀ s ∈ Icc a b, ∀ᶠ z : ℝ × ℝ in 𝓝 (s,0), Active (pencil P G H z.1 z.2) X M

theorem Triple.near (h : Triple (pencil P G H t 0) x) :
    ∃ M E, E ∈ 𝓝 x ∧ ∀ᶠ s in 𝓝 t, ∀ᶠ z : ℝ × ℝ in 𝓝 (s,0),
      ∀ X ⊆ E, Active (pencil P G H z.1 z.2) X M := by
  let w : (ℝ × ℝ) × Space k := ((t,0),x)
  have hp := ((pencil_cont P G H).comp continuous_fst).tendsto w
  obtain ⟨M,hM⟩ := h.stable hp (continuous_snd.tendsto w)
  obtain ⟨F,hF,E,hE,hFE⟩ := mem_nhds_prod_iff.mp hM
  have hc : Continuous (fun s : ℝ ↦ (s,(0:ℝ))) := continuous_id.prodMk continuous_const
  have he := hc.continuousAt (x := t) (eventually_eventually_nhds.mpr
    (show ∀ᶠ z in 𝓝 (t,(0:ℝ)), z ∈ F from hF))
  refine ⟨M,E,hE,?_⟩
  filter_upwards [he] with s hs
  filter_upwards [hs] with z hz X hx
  exact ⟨(hFE (show (z,x) ∈ F ×ˢ E from ⟨hz,mem_of_mem_nhds hE⟩)).1,
    fun y hy ↦ (hFE (show (z,y) ∈ F ×ˢ E from ⟨hz,hx hy⟩)).2⟩

end Incidence

end PMix.Fixed
