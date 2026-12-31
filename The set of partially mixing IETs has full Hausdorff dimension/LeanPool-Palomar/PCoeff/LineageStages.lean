module

public import PCoeff.LineageCode
public import PCoeff.LineageEventMoves

/-! # Actual tower stages and the ergodic exchange of a regular atlas -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)

variable (ω : ℕ → Fin U.m)

def stage (b : ℕ) : Stage U.docket (U.parameter ω)
    (height U.mat U.initialHeight ω b) U.ch.eps := by
  let t := U.atWidth ω b
  let r := (mass (product ℝ (U.route ω b)) t)⁻¹
  have ht : Normalized t := U.normalized_tail ω b
  have hr : 0 < r := inv_pos.mpr ((U.route_walk ω b).mass_pos ht)
  refine ⟨U.route ω b,r • t,U.route_walk ω b,?_,U.route_height ω b,?_⟩
  · have hw := (U.route_walk ω b).project_widths ht
    rw [U.route_parameter ω b]
    exact hw
  intro i
  have hi : U.ch.eps ≤ t i := (U.ch.zone.1 _ (U.at_mem ω b)).1 i
  rw [total_smul,show total t = 1 from ht.2,mul_one,mul_comm,Pi.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hi hr.le

theorem refines (b : ℕ) : (U.stage ω b).Refines (U.stage ω (b+1)) := by
  refine ⟨U.path [ω b],?_,U.path_walk _,?_⟩
  · change U.route ω (b+1) = U.route ω b ++ U.path [ω b]
    simp only [route,word,path,List.flatMap_append,List.append_assoc]
  intro i j
  rw [U.path_matrix,multiply,List.map_singleton,List.prod_singleton]
  exact U.mat_positive _ i j


variable {δ : ℝ} {D : Settings U.mat} (reg : Fit D δ U.initialHeight ω)
def lineage (reg : Fit D δ U.initialHeight ω) :
    Chain U.docket (U.parameter ω) D δ U.ch.eps U.initialHeight ω :=
  ⟨U.normalized ω,U.ch.small,reg,U.stage ω,U.refines ω⟩

include reg in
theorem ergodic : Ergodic (U.init.old (U.ch.cut.br.code (U.tape ω))) μ := by
  rw [U.init.old_eq]
  exact (U.lineage ω reg).ergodic

end Atlas

end PMix.Lineage
