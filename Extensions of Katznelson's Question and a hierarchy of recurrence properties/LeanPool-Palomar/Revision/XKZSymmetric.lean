module
public import Revision.XKZReverse
public import Revision.XKZSplit

/-! Count the actual occurrences in [-n,n], not a subsequence of intervals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper Lifting.Generic
variable {R : Set ℕ}

def selected (x : space R) : Set ℤ := {i | x.val i = true}

theorem independent (x : space R) : Independent (selected x) R :=
  fun n hn hp i hi => x.property n hn hp i hi

theorem count (x : space R) (n : ℕ) :
    symmetric (selected x) n =
      (avg (act R) (read R) x n + avg (back (act R)) (read R) x n -
      read R x * (1/((n:ℝ)+1))) / (2-1/((n:ℝ)+1)) := by
  classical
  let v (j : ℤ) := if j ∈ selected x then (1:ℝ) else 0
  have hx (j : ℤ) : read R (act R j x) = v j := by
    have he : act R j x ∈ event R ↔ j ∈ selected x := by
      change x.val (0+j) = true ↔ x.val j = true
      rw [zero_add]
    change (event R).indicator (fun _ => (1:ℝ)) (act R j x) = _
    simp only [Set.indicator,he,v]
  have h0 : read R x = v 0 := by simpa only [System.zero] using hx 0
  have ht := split_sum v n
  have hs : symmetric (selected x) n =
      (∑ i ∈ Finset.range (2*n+1), v (-(n:ℤ)-1+1+i)) / (2*(n:ℝ)+1) := by
    unfold symmetric proportion v
    rw [sum_boole]
    push_cast
    rfl
  rw [hs,ht,h0]
  simp only [avg,back,hx]
  have hp : (0:ℝ) < n+1 := by positivity
  have he : (1:ℝ)/((n:ℝ)+1) < 2 := by rw [div_lt_iff₀ hp]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [eq_div_iff (sub_pos.mpr he).ne']
  field_simp
  ring

end Katznelson.Correspondence.Kriz
end
