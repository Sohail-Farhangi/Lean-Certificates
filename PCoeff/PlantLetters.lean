module

public import PCoeff.PlantChain
public import PCoeff.PlantFlat

/-! # Recovering every finite prefix of the expanded path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

open Site Charts
variable (D : ℕ → Site α) (x : Choices D) {j m : ℕ}


def letters (j : ℕ) := (chain D x (j+1))[j]'(lt_of_lt_of_le
  (Nat.lt_succ_self j) (chain_length D x _))

theorem chain_get (h : j < (chain D x n).length) :
    (chain D x n)[j] = letters D x j := by
  have hh (a b : ℕ) (hab : a ≤ b) (ha : j < (chain D x a).length)
      (hb : j < (chain D x b).length) :
      (chain D x a)[j] = (chain D x b)[j] := by
    induction b,hab using Nat.le_induction with
    | base => rfl
    | succ b _ ih =>
      simp only [chain_succ D x b]
      have hk : j < (chain D x b).length := by
        have hq (t : ℕ) (ht : a ≤ t) : j < (chain D x t).length := by
          induction t,ht using Nat.le_induction with
          | base => exact ha
          | succ t _ ih => rw [chain_succ,List.length_append]; omega
        exact hq b (by assumption)
      rw [List.getElem_append_left hk]
      exact ih hk
  rcases le_total n (j+1) with hl | hl
  · exact hh _ _ hl h (lt_of_lt_of_le (Nat.lt_succ_self j) (chain_length D x _))
  exact (hh _ _ hl (lt_of_lt_of_le (Nat.lt_succ_self j) (chain_length D x _)) h).symm

theorem begin_eq (n : ℕ) :
    List.ofFn (beginWord D n (restriction D n x)) = word (letters D x)
      (depth (initial D n) (List.finRange n)) := by
  rw [chain_eq,flat_word]
  have he : (chain D x n).length = depth (initial D n) (List.finRange n) := by
    rw [← chain_eq,List.length_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn]; exact he
  intro i hi hj
  rw [chain_get,List.getElem_ofFn]
  rfl

end Plant


end Radial

end PMix.Fixed
