module
public import Revision.XDByParts
public import Revision.XDParts

/-! The product-rule identity on all independent coordinates of a kernel. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I] [DecidableEq I]
def firstRow (w : I → ℕ) (a : I → R) (f : R) (s : I → Bool) : M I :=
  purePoly (fun i => front (w i) (a i) f (s i))

def lateRow (w : I → ℕ) (a : I → R) (f : R) (s : I → Bool) : M I :=
  purePoly (fun i => shifted (w i) (a i) f (s i))

theorem pure_move (w : I → ℕ) (a v : I → R) (f : R) :
    ∑ s, parts s (purePoly v * lateRow w a f s) =
      ∑ s, parts s (purePoly v) * firstRow w a f s := by
  simp only [lateRow,firstRow,← pure_mul,parts_pure]
  unfold purePoly
  rw [← Fintype.prod_sum (fun i s => atX i (takeD s (v i * shifted (w i) (a i) f s))),
    ← Fintype.prod_sum (fun i s => atX i (takeD s (v i) * front (w i) (a i) f s))]
  simp only [← map_sum,move_d]

theorem kernel_move [Nonempty I] (w : I → ℕ) (a : I → R) (K : M I) (f : R) :
    ∑ s, parts s (K * lateRow w a f s) =
      ∑ s, parts s K * firstRow w a f s := by
  obtain ⟨T,t,v,rfl⟩ := decompose K
  simp only [Finset.sum_mul,map_sum]
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => pure_move _ _ _ _


end Katznelson.Substitutions
end
