module

public import PCoeff.Root

/-! # Convergence of the pressure zero from below -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Data
variable {ι X : Type*} {G : Gauge ι} {W : ℝ → Window ι X} (D : Data G W) {p q r u : ℝ}
include D


theorem approaches : Tendsto (root G W) (𝓝[>] 0) (𝓝 G.b) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    have ht : max x G.a ∈ Ico G.a G.b := ⟨le_max_right _ _,max_lt hx G.ab⟩
    filter_upwards [D.estimates,D.left_positive ht,D.root_spec] with u he hl hu
    apply lt_of_le_of_lt (le_max_left x G.a)
    by_contra! h
    have hi := he.slope hu.1 (Ico_subset_Icc_self ht) h
    exact hl.not_ge ((hi.trans (sub_le_self _ (mul_nonneg G.zpos.le (sub_nonneg.mpr h)))).trans_eq hu.2)
  intro x hx
  filter_upwards [D.root_spec] with u hu
  exact hu.1.2.trans_lt hx

theorem room :
    ∀ᶠ u in 𝓝[>] (0:ℝ), G.a < root G W u ∧ IsRoot G W u (root G W u) :=
  (D.approaches.eventually (lt_mem_nhds G.ab)).and D.root_spec

end Data
end Pressure
end PMix.Fixed
