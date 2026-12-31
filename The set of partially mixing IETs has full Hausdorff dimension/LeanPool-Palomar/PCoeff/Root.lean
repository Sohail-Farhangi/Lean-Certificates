module

public import PCoeff.AmbientPressure

/-! # The zero of the safe-word pressure and its location -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι X : Type*} {G : Gauge ι} {W : ℝ → Window ι X} {u p q : ℝ}


def root (G : Gauge ι) (W : ℝ → Window ι X) (u : ℝ) :=
  sSup {p | p ∈ Icc G.a G.b ∧ pressure (G.Z (W u).safe) p = 0}

def IsRoot (G : Gauge ι) (W : ℝ → Window ι X) (u p : ℝ) :=
  p ∈ Icc G.a G.b ∧ pressure (G.Z (W u).safe) p = 0

namespace Data
variable (D : Data G W)
include D

theorem tiny : Tendsto (fun u ↦ pressure (G.Z (W u).safe) G.b) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro c hc
    obtain ⟨x,hl,hr⟩ := exists_between hc
    filter_upwards [D.ambient_pressure (Real.exp_pos x) (Real.exp_lt_one_iff.mpr hr)] with u hu
    rw [Real.log_exp] at hu
    exact hl.trans_le hu.1
  intro c hc
  filter_upwards [D.ambient_pressure (r := 1/2) (by norm_num) (by norm_num)] with u hu
  exact hu.2.trans_lt hc

theorem left_positive {x : ℝ} (hx : x ∈ Ico G.a G.b) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < pressure (G.Z (W u).safe) x := by
  have ht := mul_pos G.zpos (sub_pos.mpr hx.2)
  filter_upwards [D.estimates,D.tiny.eventually (lt_mem_nhds (neg_neg_of_pos ht))] with u he hu
  have h := he.slope (Ico_subset_Icc_self hx) (right_mem_Icc.mpr G.ab.le) hx.2.le
  linarith

theorem exists_unique :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∃! p, IsRoot G W u p := by
  filter_upwards [D.estimates,D.left_positive (left_mem_Ico.mpr G.ab),
    D.ambient_pressure (r := 1/2) (by norm_num) (by norm_num)] with u he hl hr
  exact he.zero G.ab.le hl.le hr.2

theorem root_spec : ∀ᶠ u in 𝓝[>] (0:ℝ), IsRoot G W u (root G W u) := by
  filter_upwards [D.exists_unique] with u hu
  obtain ⟨p,hp,h⟩ := hu
  have he : {q | IsRoot G W u q} = {p} := Set.ext fun q ↦
    ⟨fun hq ↦ h q hq,fun he ↦ (Set.mem_singleton_iff.mp he).symm ▸ hp⟩
  change IsRoot G W u (sSup {q | IsRoot G W u q})
  rwa [he,csSup_singleton]

end Data
end Pressure
end PMix.Fixed
