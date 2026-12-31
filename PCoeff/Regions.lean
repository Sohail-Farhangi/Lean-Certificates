module

public import PCoeff.ConeBulk
public import PCoeff.RauzyVolume
public import PCoeff.RoofLength

/-! # Ambient portions of the backward cones -/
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


open scoped Pointwise

def factor (A : List (Arrow (Fin k))) := Speed.length A * (k:ℝ)
def rescaling (w : Block r A J n) := factor A * exp (roof n w)

def region (w : Block r A J n) :=
  (rescaling w)⁻¹ • ((Matrix.toLin' (product ℝ (A++spell w))) ⁻¹' bulk r)

def constant (r : Rows (Fin k)) (A : List (Arrow (Fin k))) :=
  (factor A)⁻¹ ^ k * volume.real (bulk r)

theorem factor_pos [NeZero k] (A : List (Arrow (Fin k))) : 0 < factor A :=
  mul_pos (Speed.length_pos _) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k))

theorem rescale_pos [NeZero k] (w : Block r A J n) : 0 < rescaling w :=
  mul_pos (factor_pos _) (exp_pos _)

theorem constant_pos [NeZero k] (h : Standard r) : 0 < constant r A :=
  mul_pos (pow_pos (inv_pos.mpr (factor_pos _)) _) h.bulk_pos

theorem region_volume (w : Block r A J n) :
    volume.real (region w) = constant r A * (gauge C M).wt k w := by
  have : NeZero k := C.ne
  have h := (volume_matrix (C.left.append (C.loop w))).measure_preimage
    (bulk_open r).measurableSet.nullMeasurableSet
  have ht := inv_pos.mpr (rescale_pos w)
  rw [region,measureReal_def,Measure.addHaar_smul_of_nonneg _ ht.le,h,
    Module.finrank_pi,Fintype.card_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _),rescaling,mul_inv,mul_pow,
    constant,measureReal_def,mul_right_comm _ (volume (bulk r)).toReal]
  change _ = _ * exp (-(k:ℝ)*roof n w) * _
  rw [neg_mul,exp_neg,exp_nat_mul,inv_pow,inv_pow]

include C M in
theorem rescale_ge (w : Block r A J n) :
    Speed.length (A++spell w) ≤ rescaling w := by
  have : NeZero k := C.ne
  rw [rescaling,factor,mul_assoc]
  exact (Speed.length_upper (C.loop w) A).trans
    (mul_le_mul_of_nonneg_left (size_bounds C M w).2 (Speed.length_pos _).le)

end Return

end PMix.Fixed
