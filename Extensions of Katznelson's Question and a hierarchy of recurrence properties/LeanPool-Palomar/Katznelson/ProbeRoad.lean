module
public import Katznelson.ProbeTape

/-! The actual horizontal steps and the active vertical moves are all covered by the symmetric charged graph. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s k W R L : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {c : I → ℝ} {a : I → Y} {u : Y → Grid q}

theorem horizontal (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    {x x' : Grid q} (he : Horiz q s d M x x') (y : Y) :
    Road s d M W R u a c (x,y) (x',y) 0 := by
  obtain ⟨b,hb⟩ := compress hq hM he
  change Near (x'-x) (fallback s b) (4/(M:ℝ)) at hb
  have hf := hb.translate x
  have hr := hb.neg.translate x'
  rw [sub_add_cancel,add_comm (fallback s b)] at hf
  rw [neg_sub,sub_add_cancel,add_comm (-fallback s b)] at hr
  constructor
  · refine ⟨(some (true,b),none),?_⟩
    simp [Move,delta,Channels.weight,span,hf]
  refine ⟨(some (false,b),none),?_⟩
  simp [Move,delta,Channels.weight,span,hr]

theorem vertical (x : Grid q) (y : Y) (i : I)
    (h : Active R W u a (x,y)) (h' : Active R W u a (x,y+a i)) :
    Road s d M W R u a c (x,y) (x,y+a i) (c i) := by
  have hu : Near x x (4/(M:ℝ)) := fun j => by rw [sub_self,norm_zero]; positivity
  constructor
  · refine ⟨(none,some (true,i)),?_⟩
    simp [Move,delta,Channels.weight,span_single,hu,h]
  refine ⟨(none,some (false,i)),?_⟩
  simp [Move,delta,Channels.weight,span_single,hu,h']

end Katznelson.Probes
end
