module
public import Covers.Relay

/-! Continuity of the guard, including dormant sockets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion

theorem branch_cont (t : ℕ) (b : Bool) (v : Socket) :
    Continuous (fun x : Gates × Panel => branch t x.1 x.2 b v) :=
  (feed_cont (inside t)).comp
    (f := fun x : Gates × Panel => (x.1 b v,rest t x.2 b v))
    (((continuous_apply v).comp ((continuous_apply b).comp continuous_fst)).prodMk
      ((rest_cont t b v).comp continuous_snd))

theorem tap_cont (t : ℕ) (u : Option ℕ) :
    Continuous (fun x : Gates × Panel => tap t x.1 x.2 u) := by
  apply continuous_pi
  intro i
  cases u with
  | none => exact branch_cont t false ⟨t,i⟩
  | some j =>
    simp only [tap]
    split
    · exact branch_cont t true ⟨t,i⟩
    exact continuous_const

theorem relay_cont (t : ℕ) (u : Option ℕ) :
    Continuous (fun x : Gates × Panel => relay t x.1 x.2 u) :=
  (pack t).fuse_cont.comp
    (f:=fun x : Gates × Panel => (drop t (x.2 (main u)),tap t x.1 x.2 u))
    (((drop_cont t).comp ((continuous_apply (main u)).comp continuous_snd)).prodMk (tap_cont t u))

theorem step_cont (t : ℕ) : Continuous (uncurry (step t)) := by
  apply continuous_pi
  rintro (_|(u|⟨b,v⟩))
  · exact relay_cont t none
  · exact relay_cont t (some u)
  exact (pack t).fuse_cont.comp
    (f:=fun x : Gates × Panel => (branch t x.1 x.2 b v,fun _ => 1))
    ((branch_cont t b v).prodMk continuous_const)

end Katznelson.Watch
end
