module

public import PCoeff.WingGuard
public import PCoeff.ThreadProject

/-! # A low-hit trajectory forces the central height into a slab -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

variable {H : ℕ → Row S.base.dim} {o b e d a l : ℕ} {t B η : ℝ}

open PMix.Window.Gate
variable {x y z : Row S.base.dim} {c V β : ℝ}


theorem sparse_dot (h : W.Joined Y) (hh : Trail Y 1 H b m)
    (hc : 0 < c) (ha : 0 ≤ ρ) (hle : ρ ≤ c)
    (hη : η+W.test.test.B*η < 1) (hx : 0 < total x)
    (hs : exp (-(ρ*m)) ≤ |t| * total (H b)) (hu : |t| * total (H b) ≤ exp (ρ*m))
    (hd : ‖(hat x - hat (H b)) ᵥ* prod Y 1 m‖ ≤ 1)
    (hj : ((hits H η t b m).card:ℝ) ≤ ρ*m) :
    ∃ v ∈ normals (future Y) W.test.test.B c m m (prod Y 1 m),
      |x ⬝ᵥ v| ≤ 4 * total x * exp (ρ*m) := by
  let z := snap (t • H (b+m))
  have hz : z ∈ tips (future Y) W.test.test.B c m m := by
    have he := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    apply reachable (future Y) hc hη le_rfl _ _ hh.step (hj.trans he)
    · rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_total hh.nn) (abs_nonneg t)).trans
        (hu.trans (Real.exp_le_exp.mpr he))
    · intro i _
      exact ⟨W.step_bound h (by omega),S.base.bundle_lattice S.cut S.standard.1 id _⟩
  obtain ⟨_,hm⟩ := prod_adm Y 1 m
  refine ⟨_,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
  apply normal_small hm.unit (slab_normal Y m z) hx hh.pos (by positivity) hs _ hd
  rw [smul_vecMul,← hh.eq le_rfl]
  exact err _

end Wings

end Thread

end PMix.Fixed
