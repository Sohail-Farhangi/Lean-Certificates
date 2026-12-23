module
public import Witness.RotorMotion
/-! The avoiding event is a compact rectangle. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def stripe (r : ℝ) := closedBall (0:C1) ((1/2 - 6*r)/2)

theorem stripe_mass {r : ℝ} (hr : 0 < r) (hu : r < 1/12) :
    m.real (stripe r) = 1/2 - 6*r := by
  rw [stripe,measureReal_def,AddCircle.volume_closedBall,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),min_eq_right (by linarith),
    ENNReal.toReal_ofReal (by linarith)]

theorem stripe_misses {r : ℝ} {y t : C1} (hy : y ∈ stripe r) (ht : ‖t-half‖ < 6*r) :
    y+t ∉ stripe r := by
  intro hz
  rw [stripe,mem_closedBall,dist_zero_right] at hy hz
  have h := norm_sub_le (y+t) y
  rw [add_sub_cancel_left] at h
  have hh := norm_sub_le t (t-half)
  rw [sub_sub_cancel,half_norm] at hh
  linarith



variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

variable {η : ℝ}
theorem avoids (he : Budget e (η/100)) (hη : 0 < η) (hu : η < 1/2)
    (ha : ∀ j, Accurate (T j) (e j)) (hp : ∀ j, 0 < P j) :
    ∃ K : Set Square, IsCompact K ∧
      Avoids (rotor a b (D.skewFunction he.sum)) (along T P) η K := by
  let r := η/100
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1/12 := by unfold r; linarith
  have hsmall (j) : e j < r := (he.sum.le_tsum j (fun i _ => (he.positive i).le)).trans_lt he.total
  let F := ⋂ j, D.E j
  have hf : IsClosed F := isClosed_iInter D.E_closed
  have hk : IsCompact (F ×ˢ stripe r) := hf.isCompact.prod isClosed_closedBall.isCompact
  refine ⟨_,hk,hk.measurableSet,?_,?_⟩
  · have h1 : 1-2*r < m.real F :=
      (D.E_good ha he (fun j => (hsmall j).trans (by linarith))).1
    change 1/2 - η < area.real (F ×ˢ stripe r)
    rw [measureReal_prod_prod,stripe_mass hr hr']
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < 1/2-6*r by linarith)
    unfold r at *
    nlinarith [sq_nonneg η]
  · rintro _ ⟨j,d,hd,rfl⟩
    apply Set.eq_empty_of_forall_notMem
    rintro p ⟨⟨hx,hy⟩,hc⟩
    have ht := D.vertical he.sum hp hd (mem_iInter.mp (show p.1 ∈ F from hx) j)
    have hb : remainder e j < r := (rem_le he.sum he.positive j).trans_lt he.total
    rw [mem_preimage,rotor_iterate] at hc
    exact stripe_misses hy (ht.trans (by linarith [hsmall j])) hc.2
end Score
end Witness.Torus
