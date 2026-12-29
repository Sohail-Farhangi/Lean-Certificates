module
public import Covers.Decode
public import Covers.Full
public import Covers.SignalsCont

/-! One continuous state update. The right multipliers act on all outgoing coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion

abbrev State (S : Set Profile) := (Ribbon S × Spin) × Panel
abbrev Slot := Option Site ⊕ Key
abbrev Locks := Slot → Spin
abbrev Raw := Settings × Gates
abbrev Input := Raw × Locks

abbrev answer (k : Locks) (v : Site) := k (.inl (some v))
abbrev top (k : Locks) := k (.inl none)
abbrev guard (k : Locks) (v : Key) := k (.inr v)

variable {S : Set Profile}
abbrev prob (z : State S) := z.1.1.prob

def charge (k : Locks) (x : Ribbon S) : Ribbon S :=
  ⟨(x.prob,fun v => x.lane v * (answer k v).val), fun v => by
    change ‖x.lane v * (answer k v).val‖^2 = x.prob.mass (Answer.test v)
    rw [norm_mul,Spin.norm,mul_one,x.rule]⟩

def paint (k : Locks) (x : State S) : State S :=
  ((charge k x.1.1,x.1.2 * top k),fun v => x.2 v * guard k v)

def start (t : ℕ) (p : S) (c : Raw) (z : State S) : State S :=
  ((bank t p c.1 z.1.1, out t p c.1 z.1.1 z.1.2),Watch.step t c.2 z.2)

def stage (t : ℕ) (p : S) (a : Input) (z : State S) := paint a.2 (start t p a.1 z)

instance lawMetric : MetrizableSpace (Law S) := by
  let _ := metrizableSpaceMetric Weight
  exact inferInstanceAs (MetrizableSpace {x : Weight // Legal S x})

instance ribbonMetric : MetrizableSpace (Ribbon S) := by
  let _ := metrizableSpaceMetric (Law S × Threads)
  exact inferInstanceAs (MetrizableSpace {x : Law S × Threads // valid x})

set_option synthInstance.maxSize 512 in
theorem state_metric : MetrizableSpace (State S) := inferInstance
set_option synthInstance.maxSize 512 in
theorem input_metric : MetrizableSpace Input := inferInstance

end Katznelson.Stages
end
