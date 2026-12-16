module
public import Glasner.Compact

/-! Closed displacement inequalities on the limiting subshift. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation

namespace Ladder
variable (C : Ladder)

theorem gap (p : C.omegaSpace) : sep/2 ≤ dist (p.val 1) (p.val 0) := by
  refine C.transfer (D := {f | sep/2 ≤ dist (f 1) (f 0)})
    (isClosed_le continuous_const ((continuous_apply _).dist (continuous_apply _))) 0 ?_ p
  intro n _ x
  change sep/2 ≤ dist ((C.sample n x) 1) ((C.sample n x) 0)
  rw [sample,sample,zero_add,twist_add]
  exact (le_add_of_nonneg_right (C.pos n).le).trans (C.apart n _)

theorem free (p : C.omegaSpace) : C.system 1 p ≠ p := by
  intro h
  have he := congrArg (fun q : C.omegaSpace => q.val 0) h
  change p.val (1+0) = p.val 0 at he
  rw [add_zero] at he
  have ht := C.gap p
  rw [he,dist_self] at ht
  exact (half_pos sep_pos).not_ge ht

theorem near {k : ℕ} {t : ℤ} (ht : t ∈ (C.E k).S) (p : C.omegaSpace) (q : ℤ) :
    dist (p.val (t+q)) (p.val (1+q)) ≤ 2*C.r k := by
  refine C.transfer (D := {f | dist (f (t+q)) (f (1+q)) ≤ 2*C.r k})
    (isClosed_le ((continuous_apply _).dist (continuous_apply _)) continuous_const) (k+1) ?_ p
  intro n hn x
  change dist ((C.sample n x) (t+q)) ((C.sample n x) (1+q)) ≤ _
  simp only [sample,add_assoc,twist_add]
  have he := C.held ht hn (twist (C.A n).m (q+x))
  unfold delta at he
  rw [twist_add] at he
  exact he.trans (by linarith [C.pos n])

end Ladder

end Katznelson.Glasner
end
