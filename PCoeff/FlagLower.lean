module

public import PCoeff.FlagSwept
public import PCoeff.SourceFloor

/-! # Both noninitial flag weights stay positive on the closed section -/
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


open PMix.Fixed.Order
variable {s : Side} {i : Fin k}

theorem swept_gain (hp : r.Valid) (ha : Swept r A) (hx : x ∈ baseSet r)
    (hi : (r.losing s).head? ≠ some i) :
    1 ≤ priced s r (undo A x) i := by
  obtain ⟨u,v,rfl,hu,hv,hpos,hsw⟩ := ha
  obtain ⟨e,he,he',he''⟩ := hsw s i hi
  have ht := taller hu hp hpos (height_nn hx.1)
  rw [hx.2] at ht
  rw [undo_append hu hv]
  exact (flag_fee hv hp (undo_cone hu hp hx.1) ht s i).2 e he he' he''

include C hs

theorem swept_floor (ha : Swept r A) (hx : x ∈ source r A)
    (hi : (r.losing s).head? ≠ some i) :
    (Speed.length A)⁻¹ ≤ priced s r x i := by
  obtain ⟨y,hy,rfl⟩ := hx
  have h₁ := swept_gain hs.1 ha hy hi
  have h₂ := total_bound C.left hs.1 hy.1
  have h₃ := total_mono C.left hs.1 hy.1
  rw [hy.2,mul_one] at h₂
  rw [hy.2] at h₃
  have hp := zero_lt_one.trans_le h₃
  have he : priced s r (Suspend.act r A y) i =
      (total r (undo A y))⁻¹ * priced s r (undo A y) i := by
    cases s <;> simp [priced,Suspend.act,unitVec,Suspend.up,dn,position_smul]
  rw [he]
  have hd := one_div_le_one_div_of_le hp h₂
  simp only [one_div] at hd
  exact hd.trans (le_mul_of_one_le_right (inv_pos.mpr hp).le h₁)

end Return

end PMix.Fixed
