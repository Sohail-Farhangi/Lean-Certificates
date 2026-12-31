module

public import PCoeff.WidthDistance
public import PCoeff.ChartSlices
public import PCoeff.Charts

/-! # Concrete split charts for every standard positive cut with a clean delimiter -/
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


def chartsAux (hs : Standard r) (hc : Clean (A++J))
    (H : C.br.LinearBranches returnMatrix δ)
    {B L : ℝ} (hb : ∀ n, ∀ w : Block r A J n, ∀ z,
      ‖undo (spell w) z‖ ≤ B * exp ((gauge C M).roof n w) * ‖z‖)
    (hK : (k:ℝ) ≤ L) (hδ : δ⁻¹ ≤ L) (hD : (1+k)*k*B ≤ L)
    (hA : Speed.length A ≤ L) : Charts (gauge C M) k where
  F := forwardPlane C M
  R := reversePlane C M hs hc
  X := slice J
  Y := source r A
  x₀ := C.br.nonempty.choose
  y₀ := (source_exists C hs).choose
  xmem := C.br.nonempty.choose_spec
  ymem := (source_exists C hs).choose_spec
  forward := widthMap
  reverse w := Suspend.act r (spell w)
  f_unit w z hz := by simp [widthMap,spell_nil,product,project,SectionMap.mass,hz.2.2]
  f_range w _ hz := width_apply C w hz
  r_range w _ hz := reverse_range C hs w hz
  f_add u w _ hz := width_append C u w hz
  r_add u w _ hz := reverse_add C hs u w hz
  H := normalBound r
  U := 1
  C := L
  ge := C.large.le.trans hK
  f_slice := widthSlice C
  r_slice := reverseSlice C hs
  inverse w _ hx _ hy := (width_distance C M w hx.2 hy.2 (hb _ w)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (exp_pos _).le) dist_nonneg)
  mat w := Matrix.toLin' (product ℝ (spell w))
  vol w := volume_matrix (C.loop w)
  norm w z := (width_norm C M w z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (exp_pos _).le) (norm_nonneg _))
  thin w z hz := (thin_reverse C M hs w z hz).trans (mul_le_mul_of_nonneg_right hA (exp_pos _).le)
  scale := den
  map w _ hz := width_map C w hz.2
  size w _ hz := by
    have h₁ := width_upper C M w hz.2
    refine ⟨le_trans ?_ (denom_floor C M H w hz),
      h₁.trans (mul_le_mul_of_nonneg_right hK (exp_pos _).le)⟩
    have h₀ := inv_anti₀ (inv_pos.mpr H.positive) hδ
    rw [inv_inv] at h₀
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right h₀ (exp_pos _).le

def charts (hs : Standard r) (hc : Clean (A++J)) : Charts (gauge C M) k :=
  let H := C.constants.choose_spec.choose_spec.1
  let hb := (C.inverse M hs).choose_spec.2
  chartsAux C M hs hc H (L:=max (max (k:ℝ) (C.constants.choose)⁻¹)
    (max ((1+k)*k*(C.inverse M hs).choose) (Speed.length A))) hb
    ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

end Return

end PMix.Fixed
