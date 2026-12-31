module

public import PCoeff.GuardRealize

/-! # A single complementary partial-rigidity sequence from all the finite guards -/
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

open PMix.Fixed.Clock
variable {d : ℝ}


variable {ξ : ℕ → Gaps r A J} {X : ℕ → Space k} {u : ℝ}

def Achieves (ξ : ℕ → Gaps r A J) (u : ℝ) :=
  ∀ᶠ v in 𝓝[>] u, ∃ n : ℕ, ∃ w : Block r A J n,
    guard v w ∧ ∃ᶠ j in atTop, tail ξ j n = w

include C hs in
theorem pr_achieved (hp : p.Valid) (ha : Absolute p) (hy : Normalized y)
    (ht : Travel r A J ξ X) (hh : History p r y (X 0))
    (hm : PM (p.iet y) u) (hr : Achieves ξ u) : PR (p.iet y) (1-u) := by
  let d : ℕ → ℝ := fun j ↦ (1/2:ℝ)^j
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he (j : ℕ) : 0 < d j := pow_pos (by norm_num) _
  have hx (j : ℕ) : ∃ q ≥ j, 1-u-d j ≤ μ.real (nearSet (p.iet y) q (d j)) := by
    obtain ⟨v,⟨_,w,hw,h'⟩,hv⟩ := (hr.and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (lt_add_of_pos_right u (he j))))).exists
    obtain ⟨q,hq,hv'⟩ := guard_realize C hs hp ha hy ht hh w hw h' (he j) j
    exact ⟨q,hq,(show 1-u-d j ≤ 1-v by linarith).trans hv'⟩
  choose q hq h using hx
  apply hm.pr_of_near (Order.iet_preserves hp hy) (tendsto_atTop_mono hq tendsto_id) hd
  refine (le_liminf_iff (nearMass_above _ _ _ _).isCoboundedUnder_ge
    (nearMass_below _ _ _ _)).mpr ?_
  intro b hb
  filter_upwards [hd.eventually (gt_mem_nhds (sub_pos.mpr hb))] with j hj
  simp only [nearMass,univ_inter]
  exact lt_of_lt_of_le (by linarith only [hj]) (h j)

end Return

end PMix.Fixed
