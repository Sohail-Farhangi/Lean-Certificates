module
public import Witness.Perturb
/-! One pair of angles meets all demands for coboundaries and all
tail-box demands for the prescribed chain of odometer periods. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def HitsBoxes (P : ℕ → ℕ) (a b : C1) : Prop :=
  ∀ (k : ℕ) (x y : C1) (r : ℝ), 0 < r → ∃ i ≥ k, dist (P i • a) x < r ∧ dist (P i • b) y < r

theorem angles (P : ℕ → ℕ) (hp : Tendsto P atTop atTop)
    (r : ℕ → ℕ → ℕ → ℝ) (hr : ∀ j b q, 0 < r j b q) :
    ∃ a b, HitsBoxes P a b ∧ ∀ (j b k : ℕ), ∃ q ≥ k, ‖q • a‖ < r j b q := by
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq Square
  have ht : ∀ᶠ w in residual Square, ∀ (j n k : ℕ), ∃ i ≥ k,
      dist (P i • w) (u j) < 1/((n : ℝ)+1) := by
    refine eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun n =>
      eventually_countable_forall.mpr fun k => ?_
    exact grid_hits P hp (u j) _ (fun _ => by positivity) k
  have hs : ∀ᶠ w in residual Square, ∀ (j b k : ℕ), ∃ q ≥ k, dist (q • w) 0 < r j b q := by
    refine eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun b =>
      eventually_countable_forall.mpr fun k => ?_
    exact grid_hits id tendsto_id 0 (r j b) (hr j b) k
  obtain ⟨w,h,h'⟩ := (dense_of_mem_residual (ht.and hs)).nonempty
  refine ⟨w.1,w.2,?_,?_⟩
  · intro k x y δ hd
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hu (x,y) _ (half_pos hd)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hd)
    obtain ⟨i,hi,he⟩ := h j n k
    have hl := dist_triangle (P i • w) (u j) (x,y)
    rw [dist_comm (x,y)] at hj
    have hlt : dist (P i • w) (x,y) < δ := by linarith
    rw [Prod.dist_eq,max_lt_iff] at hlt
    exact ⟨i,hi,hlt⟩
  · intro j b k
    obtain ⟨q,hq,he⟩ := h' j b k
    rw [Prod.dist_eq,max_lt_iff] at he
    exact ⟨q,hq,by simpa only [Prod.smul_fst,Prod.fst_zero,dist_zero_right] using he.1⟩
end Witness.Torus
