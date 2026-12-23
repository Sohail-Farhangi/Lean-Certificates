module
public import Witness.TailBound
/-! Orbit sums telescope on all finite initial segments. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def orbitSum (g : C1 → ℝ) (a : C1) (n : ℕ) (x : C1) :=
  ∑ i ∈ Finset.range n, g (x+i • a)

theorem orbit_telescope (f : C1 → ℝ) (a : C1) (n : ℕ) (x : C1) :
    orbitSum (fun y => f (y+a) - f y) a n x = f (x+n • a) - f x := by
  unfold orbitSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,add_smul,one_smul,← add_assoc]
    dsimp only
    abel

theorem orbit_error {n : ℕ} (hn : 0 < n) (g f : C1 → ℝ) (a x : C1) {δ : ℝ}
    (h : ∀ y, |g y - (f (y+a)-f y)| ≤ δ/n) :
    |orbitSum g a n x - (f (x+n • a) - f x)| ≤ δ := by
  rw [← orbit_telescope,orbitSum,orbitSum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun i _ => h (x+i • a))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]



variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

def F (j : ℕ) : C(C1,ℝ) := prefixWave W D.q j

theorem F_succ (j : ℕ) (x : C1) :
    D.F (j+1) x = D.F j x + (W j).w.atom (D.q j) x := by
  rw [F,prefixWave,Finset.sum_range_succ]
  rfl

theorem finite_diff (j : ℕ) (x : C1) :
    ∑ i ∈ Finset.range j, D.term i x = D.F j (x+a) - D.F j x := by
  induction j with
  | zero => simp [F,prefixWave]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,D.F_succ,D.F_succ]
    unfold term
    abel

theorem orbit_bound (he : Summable e) {j n : ℕ} (hn : 0 < n) (ht : n ≤ P j * (T j).len)
    (x : C1) :
    |orbitSum D.phi a n x - (D.F (j+1) (x+n • a) - D.F (j+1) x)| ≤ remainder e j := by
  apply orbit_error hn
  intro y
  rw [← D.finite_diff]
  exact D.protect he hn ht y
end Score
end Witness.Torus
