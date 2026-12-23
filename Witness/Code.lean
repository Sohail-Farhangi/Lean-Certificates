module
public import Witness.Subarcs
public import Mathlib.Topology.UrysohnsLemma
/-! Encoding one binary tile; no divisibility constraint on its length. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : Tile} {e : ℝ}

def safe (T : Tile) (e : ℝ) := ⋃ i ∈ T.good, arc T.len e i

theorem safe_closed (T : Tile) (e : ℝ) : IsClosed (safe T e) :=
  T.good.finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closedBall)

theorem safe_mass (ha : Accurate T e) (he : 0 < e) (hu : e < 1) :
    1-2*e < m.real (safe T e) := by
  have hL := T.bound
  have hp : (0:ℝ) < T.len := Nat.cast_pos.mpr (by omega)
  have ht := mul_lt_mul_of_pos_right ha (sub_pos.mpr hu)
  have hd : ∀ i ∈ T.good, m.real (arc T.len e i) = (1-e)/T.len :=
    fun i _ => arc_mass (by omega) he hu.le i
  rw [safe,measureReal_biUnion_finset,Finset.sum_congr rfl hd,Finset.sum_const,nsmul_eq_mul,
      ← mul_div_assoc,lt_div_iff₀ hp]
  · nlinarith [mul_nonneg (sq_nonneg e) hp.le]
  · intro i hi j hj hne
    exact arcs_disjoint (Finset.mem_range.mp (T.inside hi)) (Finset.mem_range.mp (T.inside hj))
      hne he
  · exact fun _ _ => isClosed_closedBall.measurableSet

def digitArcs (T : Tile) (e : ℝ) (a : ZMod 2) :=
  ⋃ i ∈ ((Finset.range T.len).filter fun i => T.bit i = a), arc T.len e i

theorem digits_closed (T : Tile) (e : ℝ) (a : ZMod 2) : IsClosed (digitArcs T e a) :=
  ((Finset.range T.len).filter fun i => T.bit i = a).finite_toSet.isClosed_biUnion
    (fun _ _ => isClosed_closedBall)

def bitHeight (i : ZMod 2) : ℝ := if i = 0 then 0 else 1/2

theorem interpolate (T : Tile) (he : 0 < e) :
    ∃ g : C(C1,ℝ), ∀ i < T.len, ∀ x ∈ arc T.len e i, g x = bitHeight (T.bit i) := by
  have hd : Disjoint (digitArcs T e 0) (digitArcs T e 1) := by
    apply Set.disjoint_left.mpr
    simp only [digitArcs,mem_iUnion,Finset.mem_filter,Finset.mem_range]
    rintro x ⟨i,⟨hi,h₀⟩,hx⟩ ⟨j,⟨hj,h₁⟩,hy⟩
    apply Set.disjoint_left.mp (arcs_disjoint hi hj _ he) hx hy
    rintro rfl
    simp [h₀] at h₁
  obtain ⟨f,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
    (digits_closed T e 0) (digits_closed T e 1) hd
  refine ⟨⟨fun x => f x / 2,by fun_prop⟩,?_⟩
  intro i hi x hx
  change f x / 2 = _
  have hm : x ∈ digitArcs T e (T.bit i) :=
    mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,rfl⟩,hx⟩
  rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) (T.bit i) with h|h
  · rw [h] at hm ⊢
    simp [h0 hm, bitHeight]
  · rw [h] at hm ⊢
    simp [h1 hm, bitHeight]
end Witness.Torus
