module

public import PCoeff.BackTile
public import PCoeff.BracketStart
public import PCoeff.HeightBoost

/-! # The fixed positive suffix puts all return heights uniformly inside -/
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


include C hs

theorem source_floor (hx : x ∈ source r A) (i : Fin k) :
    (Speed.length A)⁻¹ ≤ height r x i := by
  have : NeZero k := C.ne
  obtain ⟨u,hu,rfl⟩ := hx
  have h₁ := taller C.left hs.1 C.lp (height_nn hu.1) i
  have h₂ := total_bound C.left hs.1 hu.1
  have h₃ := total_mono C.left hs.1 hu.1
  rw [hu.2] at h₁ h₂ h₃
  rw [mul_one] at h₂
  have hp := zero_lt_one.trans_le h₃
  change (Speed.length A)⁻¹ ≤ row r ((total r (undo A u))⁻¹ • undo A u) i
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  have hd := one_div_le_one_div_of_le hp h₂
  simp only [one_div] at hd
  exact hd.trans (le_mul_of_one_le_right (inv_pos.mpr hp).le h₁)

theorem source_near (hx : x ∈ source r A) (hy : y ∈ source r A) :
    Near r x y (Speed.length A)⁻¹ (1+2*((Speed.length A)⁻¹)⁻¹) := by
  have hh := C.large.trans_le (Speed.length_ge A)
  exact near_start (source_base C hs hx) (source_base C hs hy)
    (inv_pos.mpr (zero_lt_one.trans hh)) (inv_lt_one_of_one_lt₀ hh).le
    (source_floor C hs hx) (source_floor C hs hy)

end Return

end PMix.Fixed
