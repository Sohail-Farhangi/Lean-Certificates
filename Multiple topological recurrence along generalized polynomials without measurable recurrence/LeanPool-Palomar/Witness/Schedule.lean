module
public import Witness.Resonance
/-! Recursive selection of the periods. No estimates for the
non-analytic witnesses are used here except through growth requests. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ}

def prefixWave (W : Words T e) (q : ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, (W i).w.atom (q i)

structure Score (W : Words T e) (P : ℕ → ℕ) (a b : C1) where
  q : ℕ → ℕ
  M : ℕ → ℕ
  positive : ∀ j, 0 < q j
  small : ∀ j, Small (W j).w (q j) a j (M j) (e j)
  protects : ∀ i j, i < j → P i * (T i).len ≤ M j
  move : ∀ j, Control (T j) a b (q j) (P j) (prefixWave W q j) (e j) (W j).radius

theorem schedule {W : Words T e} {P : ℕ → ℕ} {a b : C1}
    (h : Resonant P W a b) (hp : Tendsto P atTop atTop) (he : ∀ j, 0 < e j)
    (init : ℕ) (demand : ℕ → ℕ → ℕ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ init ≤ P (u 0) ∧
      (∀ j, demand j (P (u j)) * P (u j) ≤ P (u (j+1))) ∧
      Nonempty (Score W (P ∘ u) a b) := by
  choose q i hq hs hk ht hc using h.next hp he
  let next : ℕ → Need → Need := fun j s =>
    ⟨i j s + 1, demand j (P (i j s)) * P (i j s), max s.M (P (i j s) * (T j).len),
      s.F + (W j).w.atom (q j s)⟩
  let s : ℕ → Need := Nat.rec ⟨0,init,0,0⟩ next
  let u := fun j => i j (s j)
  let f := fun j => q j (s j)
  have hM : Monotone (fun j => (s j).M) :=
    monotone_nat_of_le_succ fun j => le_max_left _ _
  have hF (j) : (s j).F = prefixWave W f j := by
    induction j with
    | zero =>
      rw [prefixWave,Finset.range_zero,Finset.sum_empty]
      rfl
    | succ j ih =>
      rw [prefixWave,Finset.sum_range_succ]
      exact congrArg (· + (W j).w.atom (f j)) ih
  have hu : StrictMono u :=
    strictMono_nat_of_lt_succ fun j => hk (j+1) (s (j+1))
  refine ⟨u,hu,ht 0 (s 0),fun j => ht (j+1) (s (j+1)),⟨⟨f,fun j => (s j).M,
    fun j => hq j (s j),fun j => hs j (s j),?_,?_⟩⟩⟩
  · intro l j hlj
    exact le_trans (show P (u l) * (T l).len ≤ (s (l+1)).M from le_max_right _ _) (hM hlj)
  · intro j
    rw [← hF j]
    exact hc j (s j)
end Witness.Torus
