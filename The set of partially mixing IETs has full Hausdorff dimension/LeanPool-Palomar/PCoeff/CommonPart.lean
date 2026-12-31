module

public import PCoeff.HeightBoost
public import PCoeff.LooseNorm

/-! # Removing a common component at the positive left end -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {A J : List (Arrow (Fin k))}

variable {D L U R c η : ℝ}


theorem subtract_after (hJ : Walk p J p) (hv : Walk p v p) (hp : p.Valid)
    (hs : ∀ i j, 0 < product ℝ J i j) (hz : Loose p z D) (hy : y ∈ cone p)
    (ht : 0 ≤ t) (hh : t * Speed.length J * total p y ≤ total p z)
    (hb : D + t * total p (undo (J++v) y) ≤ R) :
    Loose p (undo (J++v) z - t • undo (J++v) y) R := by
  have hu : ∀ i, t * height p (undo J y) i ≤ height p (undo J z) i := by
    intro i
    refine (mul_le_mul_of_nonneg_left (scale_height hJ hp hy i) ht).trans ?_
    rw [← mul_assoc]
    exact hh.trans (taller hJ hp hs hz.nn i)
  have hg := (hz.pass hJ hp).recentre (undo_cone hJ hp hy) ht hu
    (le_refl (D + t * total p (undo J y)))
  refine (hz.pass (hJ.append hv) hp).recentre (undo_cone (hJ.append hv) hp hy) ht
    (fun i ↦ ?_) hb
  have he := (hg.pass hv hp).nn i
  rw [map_sub,map_smul,height_sub] at he
  rw [undo_append hJ hv,undo_append hJ hv]
  exact sub_nonneg.mp he

theorem remove_step {y z : Fin k → ℝ}
    (hJ : Walk p J p) (hv : Walk p v p) (hp : p.Valid)
    (hs : ∀ i j, 0 < product ℝ J i j)
    (hy : y ∈ cone p) (ht : 0 < total p y) (hz : Loose p z (D * total p y))
    (hD : 0 ≤ D) (hc : 0 < c) (hc' : c * Speed.length J ≤ 1)
    (hU : total p z ≤ U * total p y)
    (hg : 2 * total p y ≤ total p (undo (J++v) y)) :
    Loose p (undo (J++v) z - (c * (total p z / total p y)) • undo (J++v) y)
      ((D/2 + c * U) * total p (undo (J++v) y)) := by
  have h₀ := hz.total_nn
  refine subtract_after hJ hv hp hs hz hy (by positivity) ?_ ?_
  · rw [show c*(total p z/total p y)*Speed.length J * total p y =
        c*Speed.length J*total p z by field_simp]
    exact mul_le_of_le_one_left h₀ hc'
  rw [add_mul]
  exact add_le_add (by linarith only [mul_le_mul_of_nonneg_left hg hD])
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ ht).mpr hU) hc.le) ((by positivity : 0 ≤ 2*total p y).trans hg))

end Suspend

end PMix.Fixed
