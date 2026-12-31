module

public import PCoeff.RauzyVolume
public import PCoeff.RoofLength
public import PCoeff.InverseBounds

/-! # The covering atlas for a positive cut in any standard order -/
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


open Suspend

theorem thin_width (H : C.br.LinearBranches returnMatrix δ)
    (w : Block r A J n) (hx : x ∈ tile w) :
    ‖undo (spell w) x‖ ≤ δ⁻¹*exp (-(gauge C M).roof n w) := by
  rw [← C.proj] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  have hm := mass_pos (C.loop w).positiveColumns.col hz.2
  rw [project,map_smul,cancel' (C.loop w),norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hm),exp_neg,← mul_inv]
  exact (mul_le_of_le_one_right (inv_pos.mpr hm).le (bound_simplex hz.2)).trans
    (by simpa only [one_div] using one_div_le_one_div_of_le (mul_pos H.positive (exp_pos _)) (denom_floor C M H w hz))

include C in
theorem Cut.inverse (h : Standard r) :
    ∃ L : ℝ, 0 < L ∧ ∀ n, ∀ w : Block r A J n, ∀ z,
      ‖undo (spell w) z‖ ≤ L * exp ((gauge C M).roof n w) * ‖z‖ := by
  obtain ⟨K,hK,h⟩ := h.inverse_bound
  exact ⟨K*k,mul_pos hK (zero_lt_one.trans C.large),fun _ w z ↦
    (h _ (C.loop w) z).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (size_bounds C M w).2 hK.le).trans_eq
      (mul_assoc _ _ _).symm) (norm_nonneg _))⟩

def atlasAux (H : C.br.LinearBranches returnMatrix δ)
    {L : ℝ} (hL : 0 < L) (h : ∀ n, ∀ w : Block r A J n, ∀ z,
      ‖undo (spell w) z‖ ≤ L * exp ((gauge C M).roof n w) * ‖z‖) :
    Atlas (gauge C M) k where
  C := max L δ⁻¹
  H := k
  pos := lt_max_of_lt_left hL
  ge := C.large.le
  tile := tile
  Q w := {
    inv := undo (spell w)
    vol := volume_inverse (C.loop w)
    normal := fun _ hx _ hy ↦ simp_normal _ hx.2 _ hy.2
    upper := fun z ↦ (h _ w z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le) (norm_nonneg _))
    base := fun _ hx ↦ (thin_width C M H w hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le) }

def atlas (h : Standard r) : Atlas (gauge C M) k :=
  atlasAux C M C.constants.choose_spec.choose_spec.1
    (C.inverse M h).choose_spec.1 (C.inverse M h).choose_spec.2

theorem Travel.trace {ξ : ℕ → Gaps r A J} {X : ℕ → Space k} (h : Standard r)
    (hX : Travel r A J ξ X) (hy : ∀ j, History p r y (X j)) :
    itinerary (atlas C M h) y ξ :=
  fun j ↦ ⟨X j,hX.inside C j,(hy j).reenter (hX.1 j).2⟩

end Return

end PMix.Fixed
