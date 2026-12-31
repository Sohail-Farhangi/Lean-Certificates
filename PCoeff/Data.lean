module

public import PCoeff.Witness
public import PCoeff.GeometricCost

/-! # Uniform volume and thin-boundary inputs for the section -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι X : Type*} (G : Gauge ι) (W : ℝ → Window ι X) {c r p : ℝ}


structure Data (G : Gauge ι) (W : ℝ → Window ι X) where
  volume : ℝ
  vpos : 0 < volume
  full : ∀ n, volume < G.mass (Set.univ : Set (Word ι n)) G.b
  ceiling : ℝ
  bounded : ∀ n, G.mass (Set.univ : Set (Word ι n)) G.b ≤ ceiling
  small : ∀ n w, ∀ᶠ u in 𝓝[>] (0:ℝ), w ∈ (W u).safe n
  decay : ℝ
  decay_mem : decay ∈ Ioo (0:ℝ) 1
  band : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[>] (0:ℝ),
    ∀ j, G.toll (W u).bad G.a j ≤ ε * decay^j

namespace Data
variable {G W} (D : Data G W)

theorem lower (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n, D.volume * r^n ≤ G.Z (W u).safe G.b n := by
  obtain ⟨N,hn,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').eventually (gt_mem_nhds D.vpos))).exists
  have hb : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n ∈ Set.Iic N, D.volume ≤ G.Z (W u).safe G.b n :=
    (Set.finite_Iic N).eventually_all.mpr fun n _ ↦ safe_for_small G W D.small (D.full n)
  filter_upwards [hb] with u hu
  exact block_floor (G.lower_mul (W u).test (right_mem_Icc.mpr G.ab.le)) D.vpos
    hr hr' hn ht.le hu

end Data
end Pressure
end PMix.Fixed
