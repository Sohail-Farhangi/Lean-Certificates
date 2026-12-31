module

public import PCoeff.LevelUp

/-! # A hit with strict slack gives guards on all sufficiently large rectangles -/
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

open Radial.Plant Beds
variable (Y : ℤ → Bundle (Gaps r A J)) {u' : ℝ}


include C M hs hc hb hw in
theorem guards_late (hx : x ∈ slice J) (hy : y ∈ source r A)
    (hd : 0 < δ) (hδ : ∀ x ∈ slice J, ∀ i, δ ≤ x i)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (ht : Speed.length A * u ≤ δ^2 / 2)
    (hh : Wins H u x y f) (hl : level H u x y f < 0) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ w : Block r A J n,
      ∀ V : Block r A J m, x ∈ tile V → y ∈ reverseTile w →
        guard u (Fin.append (Fin.append w H) V) := by
  have : NeZero k := C.ne
  obtain ⟨D,b,hD,hb',hL⟩ := layer_rate C M hs hc
  let R := bill δ D H
  have he : Tendsto (fun n : ℕ ↦ R * exp (-b*n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hb'))).const_mul R
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (neg_pos.mpr hl)))
  refine ⟨N,fun n m hn hm w V h₁ h₂ ↦ ?_⟩
  let e := exp (-b*N)
  have hA := Speed.length_pos A
  have he' : 0 < e := exp_pos _
  have le {j : ℕ} (h : N ≤ j) : exp (-b*j) ≤ e :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr h) (neg_nonpos.mpr hb'.le))
  have h₃ := (hL n).1.trans (mul_le_mul_of_nonneg_left (le hn) hA.le)
  refine guarded C hs w H V (f:=f) (B:=1-u+2*Speed.length A * e) hu.2
    (by linarith only [h₃,mul_pos hA he']) ?_
  intro x' hx' y' hy'
  exact persists C hs hb hw hx (C.contained V hx') hy (tile_source C hs w hy')
    hd hδ hu ht hh (((hL m).2.1 V x h₁ x' hx').trans (mul_le_mul_of_nonneg_left (le hm) hD))
    (((hL n).2.2 w y h₂ y' hy').trans (mul_le_mul_of_nonneg_left (le hn) hD))
    (pays C δ hD (le_refl R)) he' (hN N le_rfl)

end Return

end PMix.Fixed
