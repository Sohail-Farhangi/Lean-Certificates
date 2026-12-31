module

public import PCoeff.ShellLift

/-! # Support in the width window -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shell
open Radial Sector MeasureTheory.Measure Module
open scoped Matrix Classical
variable {k : ℕ} {s t : ℝ} {x y : Space k}
  {G F : Set (Space k × Space k)} {P Q : Space k × Space k → ℝ}
  {L M : Space k →ₗ[ℝ] ℝ} {H : Space k →ₗ[ℝ] Space k}
  {U V X Y : Set (Space k)} {m : ℝ}


def along (L : Space k →ₗ[ℝ] ℝ) (a : Space k × Space k) := L a.1

theorem along_gauge (hp : ∀ a ∈ G, 0 < L a.1) : Gauge G (along L) :=
  ⟨L.continuous_of_finiteDimensional.measurable.comp measurable_fst,hp,
    fun t _ a ↦ by rw [along,along,dilate_apply]; exact map_smul L t a.1⟩

def over (L M : Space k →ₗ[ℝ] ℝ) (H : Space k →ₗ[ℝ] Space k)
    (X Y : Set (Space k)) (G : Set (Space k × Space k)) :=
  strip (lift L M H X Y G) (along L)

theorem over_meas (hX : MeasurableSet X) (hY : MeasurableSet Y) (hg : MeasurableSet G) :
    MeasurableSet (over L M H X Y G) :=
  strip_meas (lift_stable hX hY hg) (along_gauge fun _ h ↦ h.2.2.2.1)

theorem over_cut (h : (x,y) ∈ over L M H X Y G) :
    x ∈ Sector.cut L X 2 := ⟨h.1.1,h.1.2.2.2.1,h.2.2⟩

theorem over_domain (h : (x,y) ∈ over L M H X Y G) :
    L x ∈ Ioc (1:ℝ) 2 := h.2

theorem over_within (L M : Space k →ₗ[ℝ] ℝ) (H : Space k →ₗ[ℝ] Space k)
    (X Y : Set (Space k)) (G : Set (Space k × Space k)) :
    over L M H X Y G ∩ Sector.cut L X 2 ×ˢ univ = over L M H X Y G := by
  exact inter_eq_self_of_subset_left fun _ h ↦ ⟨over_cut h,trivial⟩

end Shell
end PMix.Fixed
