module

public import PCoeff.LinePair
public import PCoeff.LineMiss

/-! # Finite sums of bilinear certificates for flag defects -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}


theorem pair_sum {α : Type} {E : Finset α} (T : α → ℝ) (hh : ∀ i ∈ E, Pair m x y (T i)) :
    Pair (E.card*m) x y (∑ i ∈ E, T i) := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp,?_⟩
    simp [mulVec,dotProduct]
  | @insert i E hi ih =>
    have h₁ := hh i (mem_insert_self i E)
    have h₂ := ih (fun j hj ↦ hh j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi,Nat.succ_mul,add_comm,sum_insert hi]
    exact h₁.add h₂

theorem term (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (hL : L.length+1 ≤ fee p) (i : Fin k)
    (hf : Line (fee p) F) (y : Fin k → ℝ) :
    Pair (fee p * (1+rate p N)) x y (F y * miss p v L i x) := by
  obtain ⟨G,hg,he,_⟩ := upper_support hp hx hn hL i
  obtain ⟨a,ha,ha'⟩ := hf.rep y
  obtain ⟨b,hb,hb'⟩ := hg.rep x
  rw [he,ha',hb']
  exact outer ha hb x y

end Pencil

end PMix.Fixed
