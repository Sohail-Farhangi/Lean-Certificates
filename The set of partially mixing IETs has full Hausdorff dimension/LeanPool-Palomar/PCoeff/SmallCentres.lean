module

public import PCoeff.Catalogue

/-! # Small central returns have a geometric ambiguity cost -/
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

open Radial.Band
variable {i j : Fin k} {t : ℝ}

open Pressure.Gauge
variable {H : Matrix (Fin k) (Fin k) ℝ}

variable {X : Type} (W : ℝ → Window (Gaps r A J) X) {b B t' : ℝ} {j₀ : ℕ}


include C M hs hc in
theorem small_centres (H : Catalogue W) :
    ∃ D d ρ : ℝ, 0 < D ∧ 0 < d ∧ ρ ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j,
        (gauge C M).smallFee ((W u).bad j) (d*j) (D*ρ^j) := by
  obtain ⟨B,b,hB,hb,j₀,h⟩ := H
  let G := gauge C M
  obtain ⟨d,hd,hd₁,hd₂⟩ := speed_choice hB hb j₀ G.zpos
  have hc' := charge_pos C hs
  refine ⟨C.charge*B,d,exp (-(b/2)),mul_pos hc' hB,hd,
    ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩,?_⟩
  filter_upwards [h] with u hu j w hw
  have hj : j₀ ≤ j := by
    have hh := G.large 1 w
    rw [Nat.cast_one,one_mul] at hh
    exact_mod_cast (le_of_mul_le_mul_left (hd₂.trans (hh.trans hw)) hd)
  obtain ⟨t,L,ht,hL,he⟩ := hu j hj w
  refine (charge_all C M hs hc ht _ _ he).trans ?_
  rw [mul_left_comm,mul_assoc C.charge,← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (hL.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB.le)) hc'.le
  change roof 1 w ≤ d*j at hw
  linarith only [mul_le_mul_of_nonneg_left hw hB.le,
    mul_le_mul_of_nonneg_right hd₁ (Nat.cast_nonneg (α:=ℝ) j)]

end Return

end PMix.Fixed
