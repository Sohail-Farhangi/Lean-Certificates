module

public import PCoeff.LevelRate
public import PCoeff.LevelSplit

/-! # The uniform boundary alternative for the concrete detector -/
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

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}

variable (hb : Bent r) (hw : Swept r A)

open PMix.Fixed.Pencil

variable {x' y' : Space k} {e E D : ℝ}

variable {V : Block r A J n} {R : ℝ}


include C M hs hc hb hw

theorem test_alternative : Alternative (test r A J) := by
  have : NeZero k := C.ne
  obtain ⟨δ,hd,hδ⟩ := C.right.slice_floor C.rp
  obtain ⟨D,b,hD,hb',hL⟩ := layer_rate C M hs hc
  obtain ⟨K,hK,hK'⟩ := pays_all C hd hD
  have hA := Speed.length_pos A
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), Speed.length A * u ≤ δ^2/2 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < (δ^2/2) / Speed.length A by positivity))] with u hu
    rw [mul_comm]
    exact (lt_div_iff₀ hA).mp hu |>.le
  refine ⟨K,b,hK,hb',0,?_⟩
  filter_upwards [he,unit_small] with u ht hu j _ c w v x hx y hy hh
  obtain ⟨f,hf⟩ := mem_test.mp hh
  have hr : 0 ≤ roof 1 c := (mul_nonneg (Nat.cast_nonneg 1) C.log_pos.le).trans (C.linear c)
  obtain ⟨he,hx',hy'⟩ := hL j
  have h₁ := C.contained v hx
  have hh' := large_hit C hs hb hw (hδ _ h₁) h₁ (tile_source C hs w hy) hu hf
  exact split_level C hs hb hw hx hy hd hδ hu ht hf (hx' _ _ hx) (hy' _ _ hy)
    (hK' c u hh') (zero_le_one.trans (budget_one hK hr)) (exp_pos _) he

theorem test_cover {R : Orders k} (hr : presents R r) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ L : Margin r A J (k-σ),
      ∃ B : Boundary C L (window C hs (test r A J)), (sectionOf C L _ B).Cover R :=
  detector_upper C M hs hc _ hr (fades C hs hb hw) (test_alternative C M hs hc hb hw)

end Return

end PMix.Fixed
