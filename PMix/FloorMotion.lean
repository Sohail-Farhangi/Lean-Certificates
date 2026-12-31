module

public import PMix.Event
public import PMix.DenseColumn
public import PMix.PulseLaw

/-! # Forward transport and orthogonality inside an actual Rauzy column -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Rauzy PMix.Motion PMix.Tower MeasureTheory Set
open scoped InnerProductSpace
namespace PMix.Reversal.Stage

variable {n : ℕ} {x h : Row (n+2)} {σ : ℝ} (W : Stage x h σ) {J : Fin (n+2)} {u : ℕ}

theorem move (hx : Normalized x) (hu : u < (itinerary W.word J).length) :
    rep (evenOrder n) hx (up u) (event (W.floorSet J 0)) = event (W.floorSet J u) := by
  apply transport _ hx u (W.floor_meas (itinerary_pos _ _)) (W.floor_meas hu)
  · have he := W.path.level_base (even_valid _) W.cut J 0
    rwa [base,hx.2] at he
  rw [← even_iet]
  simp [floorSet,level]

theorem pulse (hx : Normalized x) (J : Fin (n+2)) :
    OrthogonalPulse (fun j ↦ rep (evenOrder n) hx (up j))
      (event (W.floorSet J 0)) (itinerary W.word J).length := by
  intro i hi j hj hn
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hd := W.path.level_disjoint (even_valid _) W.cut hi' hj'
    (fun he ↦ hn (Prod.mk.inj he).2.symm)
  change Disjoint (W.floorSet J i) (W.floorSet J j) at hd
  rw [W.move hx hi',W.move hx hj',event_pair (W.floor_meas hi') (W.floor_meas hj'),
    disjoint_iff_inter_eq_empty.mp hd,measureReal_empty,Complex.ofReal_zero]

theorem pulse_area (hx : Normalized x) (J : Fin (n+2)) :
    ((itinerary W.word J).length : ℝ) * ‖event (W.floorSet J 0)‖^2 ≤ 1 := by
  have hh := itinerary_pos W.word J
  rw [event_energy (W.floor_meas hh),W.mass hx hh, W.length,← W.area hx]
  refine Finset.single_le_sum (f:=fun i ↦ h i * W.width i) (fun i _ ↦ ?_) (Finset.mem_univ J)
  rw [← W.length]
  exact mul_nonneg (Nat.cast_nonneg _) (W.positive i).le

end PMix.Reversal.Stage
