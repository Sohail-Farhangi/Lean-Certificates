module

public import PCoeff.AcrossGap
public import PCoeff.VolumeLaw

/-! # A local memory bound on the two-sided return process -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Sector
variable {U V : Set (Space k)}

open Rare
variable {b : ℝ} {w : Block r A J n}


include C M hs hc in
theorem process_local (H : Detector r A J) :
    Volumes.Local (tapeLaw r A J) (window C hs H 0) (fun n ↦ 2*(2*blur C M n)) := by
  let W := window C hs H 0
  refine ⟨fun n l E ↦ meas_event l E,
    fun n ↦ mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (blur_nonneg C M n)),?_,?_⟩
  · simpa only [mul_zero] using (((blur_decay C M).const_mul 2).const_mul 2)
  intro a₀ b₀ c₀ d₀ U V hu hv n w hb
  let s := c₀-(n:ℤ)
  let m := (s-a₀).toNat
  obtain ⟨E,hE⟩ := realize W hu (l:=s-m) (m:=m) (by unfold m; omega) (by unfold s; omega)
  let R := atom W s w
  have hr : Cylinder W.letters s (s+n-1) R := cyl_atom (W:=W) s w
  have ht := extend_left hr hv (by unfold s; omega)
  let l := n+(d₀-s+1).toNat
  obtain ⟨F,hF⟩ := realize W ht (l:=s) (m:=l) le_rfl (by unfold l; omega)
  change U = event (s-m) E at hE
  change V ∩ R = event s F at hF
  have hh : event s F ⊆ letterAt s w := hF ▸ Set.inter_subset_right
  obtain ⟨z,hz⟩ := center_mem C w
  have h₁ := across_gap C M hs hc s E F hz (by unfold l; omega) hh
  have h₂ := across_gap C M hs hc s E {w} hz le_rfl (fun _ h ↦ h)
  have hR : R = event s {w} := rfl
  change |(tapeLaw r A J).real (U ∩ V ∩ R) * _ - _ * _| ≤ _
  rw [← hE,← hF] at h₁
  rw [← hE,← hR] at h₂
  rw [Set.inter_assoc]
  exact center_error measureReal_nonneg measureReal_nonneg h₁ h₂

end Return

end PMix.Fixed
