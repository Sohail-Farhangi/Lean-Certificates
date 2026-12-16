module
public import Katznelson.Chosen
public import Katznelson.Frozen

/-! Ambient names for the limit construction. The base coordinates
lie in a product of cycles; coherence is automatic in the closed
tails. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)

open TopologicalSpace Set

scoped instance cycleTopology (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
scoped instance cycleDiscrete (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩
instance nz (i : ℕ) : NeZero (C.A i).T := ⟨(C.A i).pos.ne'⟩

abbrev Base := ∀ i : ℕ, ZMod (C.A i).T
abbrev Names := C.Base × (ℕ → ℤ → Spin)

theorem compact : CompactSpace C.Names := by unfold Names Base; infer_instance
theorem metric : MetrizableSpace C.Names := by unfold Names Base; infer_instance

def shift : System C.Names where
  run s p := (fun i => p.1 i + (s:ZMod (C.A i).T),fun a t => p.2 a (s+t))
  zero p := by simp
  add s t p := by simp [add_comm s t,add_assoc]
  cont s := by
    refine Continuous.prodMk (continuous_pi fun i => ?_)
      (continuous_pi fun a => continuous_pi fun t => ?_)
    · exact (continuous_of_discreteTopology (f := fun y : ZMod (C.A i).T => y+s)).comp
        ((continuous_apply i).comp continuous_fst)
    exact (continuous_apply (s+t)).comp ((continuous_apply a).comp continuous_snd)

def sample (n : ℕ) (x : ℤ) (w : Spin) : C.Names :=
  (fun _ => x,fun a t => (C.A n).F a (x+t) w)

theorem advance (n : ℕ) (x i : ℤ) (w : Spin) :
    C.shift i (C.sample n x w) = C.sample n (x+i) w := by
  apply Prod.ext
  · funext j
    exact (Int.cast_add x i).symm
  funext a t
  change (C.A n).F a (x+(i+t)) w = (C.A n).F a (x+i+t) w
  rw [add_assoc]

def tail (k : ℕ) : Set C.Names := {p | ∃ n ≥ k, ∃ x : ℤ, C.sample n x 1 = p}

def omegaSpace : Set C.Names := ⋂ k : ℕ, closure (C.tail k)

theorem closed : IsClosed C.omegaSpace := isClosed_iInter fun _ => isClosed_closure

theorem stable : C.shift.Invariant C.omegaSpace := by
  intro i p hp
  refine mem_iInter.mpr fun k => ?_
  have h : MapsTo (C.shift i) (C.tail k) (C.tail k) := by
    rintro _ ⟨n,hn,x,rfl⟩
    exact ⟨n,hn,x+i,(C.advance n x i 1).symm⟩
  exact h.closure (C.shift.cont i) (mem_iInter.mp hp k)

instance inhabited : Nonempty C.omegaSpace := by
  have hn (k : ℕ) : (closure (C.tail k)).Nonempty :=
    ⟨C.sample k 0 1,subset_closure ⟨k,le_rfl,0,rfl⟩⟩
  have hd (k : ℕ) : closure (C.tail (k+1)) ⊆ closure (C.tail k) := by
    apply closure_mono
    rintro p ⟨n,hn,h⟩
    exact ⟨n,by omega,h⟩
  exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    hd hn isClosed_closure.isCompact (fun _ => isClosed_closure)).to_subtype

instance compactSpace : CompactSpace C.omegaSpace :=
  isCompact_iff_compactSpace.mp C.closed.isCompact

abbrev system := C.shift.Restricted _ C.stable

end Chain

end Katznelson.Tower
end
