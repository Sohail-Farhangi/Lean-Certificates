module

public import PCoeff.SplitEscape

/-! # Size of a central return with a successful comparison -/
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


include C

theorem den_le (H : Block r A J 1) (hx : x ∈ slice J) :
    den H x ≤ Speed.length (spell H) := by
  refine (mass_le_entries (C.loop H).positiveColumns.col hx.2).trans_eq ?_
  rw [entries_walk]

include hs hb hw

theorem large_hit (hδ : ∀ i, δ ≤ x i)
    (hx : x ∈ slice J) (hy : y ∈ source r A) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hh : Wins H u x y f) : δ < Speed.length (spell H) * (Speed.length A * u) := by
  obtain ⟨i,hi⟩ := beyond C hs hx hy hu.2 hh
  exact (hδ i).trans_lt (hi.trans_le (mul_le_mul (den_le C H hx)
    (drift C hs hb hw hu.1.le (width_apply C H hx).1 hy hh.2)
    (abs_nonneg _) ((Nat.cast_nonneg _).trans (Speed.length_ge _))))

theorem fades : Fades (test r A J) := by
  have : NeZero k := C.ne
  intro g
  let H : Block r A J 1 := fun _ ↦ g
  obtain ⟨δ,hd,hδ⟩ := C.right.slice_floor C.rp
  have hh := (show Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul (Speed.length A)
  have ht := hh.const_mul (Speed.length (spell H))
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hd),unit_small] with u hu hu' x hx y hy h
  obtain ⟨f,hf⟩ := h
  exact (large_hit C hs hb hw (hδ _ hx) hx hy hu' (H:=H) hf).not_ge hu.le

end Return

end PMix.Fixed
