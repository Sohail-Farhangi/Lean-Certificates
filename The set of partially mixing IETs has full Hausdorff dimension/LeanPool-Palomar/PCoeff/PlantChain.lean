module

public import PCoeff.PlantPrice

/-! # Concatenating the variable-length site words -/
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


def stretch (j : ℕ) := List.ofFn ((D j).word (x j))

def chain (n : ℕ) := (List.range n).flatMap (stretch D x)

theorem chain_succ (n : ℕ) :
    chain D x (n+1) = chain D x n ++ stretch D x n := by simp [chain,List.range_succ]

theorem chain_eq (n : ℕ) :
    List.ofFn (beginWord D n (restriction D n x)) = chain D x n := by
  let E := initial D n
  let y := restriction D n x
  have h (l : List (Fin n)) : List.ofFn (run E y l) =
      (l.map Fin.val).flatMap (stretch D x) := by
    induction l with
    | nil =>
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_ofFn]; rfl
    | cons i l ih =>
      refine (List.ofFn_fin_append ((E i).word (y i)) (run E y l)).trans ?_
      rw [ih,List.map_cons,List.flatMap_cons]
      rfl
  have hm : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [beginWord,h,hm]
  rfl

theorem chain_length (n : ℕ) : n ≤ (chain D x n).length := by
  rw [← chain_eq,List.length_ofFn]
  simpa only [List.length_finRange] using steps (initial D n) (List.finRange n)

end Plant


end Radial

end PMix.Fixed
