module
public import Witness.OdoFlip
/-! One set for every move, not a family depending on the move. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set

/-- Common requirements on the subsequence of periods. -/
structure Placed {X : Type*} [MeasurableSpace X] (C : Clock X) (T : ℕ → Tile)
    (ε : ℕ → ℝ) (η : ℝ) : Prop where
  budget : Budget ε η
  accurate : ∀ j, Accurate (T j) (ε j)
  room : ∀ j, ((T j).len : ℝ) < ε j * C.radix j

variable {X : Type*} [MeasurableSpace X] {C : Clock X} {T : ℕ → Tile}
    {ε : ℕ → ℝ} {η : ℝ}

theorem Placed.many (h : Placed C T ε η) :
    1-2*η < C.R.measure.real (⋂ j, C.good T j) ∧
    (∀ᵐ x ∂C.R.measure, ∀ᶠ j in atTop, x ∈ C.good T j) :=
  (h.budget.scale (by norm_num : (0 : ℝ) < 2)).good (C.good_meas T)
    (fun j => (C.good_mass T (h.accurate j) (h.budget.positive j) (h.room j)).le)

theorem Placed.avoids (h : Placed C T ε η) :
    ∃ A, Avoids (C.Q T) (along T C.P) η A := by
  refine ⟨(⋂ j, C.good T j) ×ˢ {0},
    (MeasurableSet.iInter (C.good_meas T)).prod (measurableSet_singleton _),?_,?_⟩
  · change 1/2 - η < (C.R.measure.prod coin).real _
    rw [measureReal_prod_prod,coin_point]
    linarith [h.many.1]

  · rintro _ ⟨j,d,hd,rfl⟩
    apply eq_empty_of_forall_notMem
    rintro ⟨x,a⟩ ⟨⟨hx,ha⟩,hb⟩
    change a = 0 at ha
    replace hb := hb.2
    change (advance (C.Q T) (C.P j * d) (x,a)).2 = 0 at hb -- fiber
    rw [C.flip T (mem_iInter.mp hx j) hd a,ha] at hb
    exact (show (1 : ZMod 2) + 0 ≠ 0 by decide) hb

theorem Placed.eventual (h : Placed C T ε η) (k : ℕ) :
    ∀ᵐ p ∂(C.Q T).measure, ∀ᶠ n in via (along T C.P),
      (C.read k (advance (C.Q T) n p).1,(advance (C.Q T) n p).2) =
      (C.read k (swap p).1,(swap p).2) := by
  have hm : MeasurePreserving Prod.fst (C.Q T).measure C.R.measure :=
    measurePreserving_fst (ν := coin)
  filter_upwards [hm.quasiMeasurePreserving.ae h.many.2] with p hp
  apply via_along
  filter_upwards [hp,eventually_ge_atTop k] with j hj hk
  intro d hd
  rw [C.flip T hj hd p.2]
  exact Prod.ext (C.multiple (dvd_mul_of_dvd_left (C.divides hk) d) p.1) rfl
end Witness
