module

public import PCoeff.ShellVertical
public import PCoeff.ShellOver

/-! # Exact vertical section of an angular lift -/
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


theorem vertical (Q : Patch M Y) (h : Positive X Y H m) (hk : k ≠ 0)
    (hg : MeasurableSet G) (hx : x ∈ Sector.cut L X 2) :
    volume (Prod.mk x ⁻¹' over L M H X Y G) =
      kernel (power L x) * price M H Y G (dir L x) := by
  rcases lt_or_ge 1 (L x) with hl|hl
  · rw [← at_height Q h hk hg hx.1 hl]
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨⟨_,ha,hb,_,hc,hd⟩,_⟩ := hy
      exact ⟨⟨hb,ha⟩,hc,hd⟩
    rintro ⟨⟨hb,ha⟩,hc,hd⟩
    exact ⟨⟨hx.1,ha,hb,hx.2.1,hc,hd⟩,hl,hx.2.2⟩
  have he : Prod.mk x ⁻¹' over L M H X Y G = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ hl.not_gt (over_domain (x:=x) (y:=y) hy).1
  have hn : power L x ∉ Ioi (1:ℝ) :=
    not_lt.mpr (pow_le_one₀ hx.2.1.le hl)
  rw [he,measure_empty,kernel,indicator_of_notMem hn,zero_mul]

end Shell
end PMix.Fixed
