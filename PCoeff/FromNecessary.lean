module

public import PCoeff.RauzyAtlas
public import PCoeff.ReturnData
public import PCoeff.LateForced

/-! # Geometric upper bound from a necessary test along induced paths -/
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


variable {X : Type} (W : ℝ → Window (Gaps r A J) X) (R : Orders k)

def presents (R : Orders k) (r : Rows (Fin k)) :=
  ∀ perm ∈ R, ∃ p, Reach r p ∧ ∀ y, p.iet y = exchange perm y

def Necessary (W : ℝ → Window (Gaps r A J) X) : Prop :=
  ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ p, Reach r p → ∀ y, Normalized y → PM (p.iet y) u →
    ∀ ξ Z, Travel r A J ξ Z → History p r y (Z 0) → excludes (W u) ξ

theorem from_necessary (B : Boundary C M W) (hs : Suspend.Standard r)
    (hR : presents R r) (h : Necessary W) :
    (sectionOf C M W B).Avoidance R (atlas C M hs) := by
  refine ⟨exceptional r A J,M.small,?_⟩
  filter_upwards [h] with u hu perm hperm y hy he
  obtain ⟨p,hp,ht⟩ := hR perm hperm
  obtain ⟨ξ,Z,hz,hv⟩ := travel_exists C hp (normalized_to_simplex hy.1) he
  have hm : PM (p.iet y) u := by rw [ht]; exact hy.2.2
  have ht' := hu p hp y hy.1 hm ξ Z hz (hv 0)
  exact ⟨ξ,hz.trace C M hs hv,fun _ _ _ hw ↦ ht'.all _ hw⟩

end Return

end PMix.Fixed
