module

public import PCoeff.RayImage
public import PCoeff.EntryOrder
public import PCoeff.DetectorUpper

/-! # Width-section ray measure equals the simplex cone measure -/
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


def breadth (k : ℕ) : Space k →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' _ _ := by simp only [Pi.add_apply,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]

theorem breadth_eq (x : Space k) : breadth k x = ∑ i, x i := rfl

theorem width_rays (h : U ⊆ simplex k) (hu : MeasurableSet U) :
    rays (breadth k) U = (coneVolume k).restrict U := by
  ext V hv
  rw [rays_apply _ U hv,Measure.restrict_apply hv,coneVolume_apply (hv.inter hu)]
  congr 1
  ext x
  change (normalize x ∈ V ∩ U ∧ (0 < ∑ i, x i) ∧ (∑ i, x i) ≤ 1) ↔
    (normalize x ∈ V ∩ U ∧ (∀ i, 0 ≤ x i) ∧ (0 < ∑ i, x i) ∧ (∑ i, x i) ≤ 1)
  constructor
  · rintro ⟨hx,hp,hv⟩
    refine ⟨hx,fun i ↦ ?_,hp,hv⟩
    have ht := (h hx.2).1 i
    exact nonneg_of_mul_nonneg_right ht (inv_pos.mpr hp)
  exact fun hx ↦ ⟨hx.1,hx.2.2⟩

end Return

end PMix.Fixed
