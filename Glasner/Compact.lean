module
public import Glasner.Bounds
public import Katznelson.Dynamics

/-! Compactness of the two-sided shift limit. Use only the periodic words and their translates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Set

namespace Ladder
variable (C : Ladder)

abbrev Word := ℤ → Spin

def move : System Word where
  run s p := fun q => p (s+q)
  zero p := by simp
  add s t p := by simp [add_comm s t,add_assoc]
  cont s := continuous_pi fun q => continuous_apply _

def sample (n : ℕ) (x : ℤ) : Word := fun t => (C.A n).F (twist (C.A n).m (t+x))

def tail (k : ℕ) : Set Word := {p | ∃ n ≥ k, ∃ x : ℤ, C.sample n x = p}

def omegaSpace : Set Word := ⋂ k : ℕ, closure (C.tail k)

theorem closed : IsClosed C.omegaSpace := isClosed_iInter fun _ => isClosed_closure

theorem stable : move.Invariant C.omegaSpace := by
  intro i p hp
  refine mem_iInter.mpr fun k => ?_
  have h : MapsTo (move i) (C.tail k) (C.tail k) := by
    rintro _ ⟨n,hn,x,rfl⟩
    exact ⟨n,hn,x+i,by funext t; change _ = (C.A n).F (twist (C.A n).m (i+t+x)); unfold sample; rw [show t+(x+i) = i+t+x by omega]⟩
  exact h.closure (move.cont i) (mem_iInter.mp hp k)

instance inhabited : Nonempty C.omegaSpace := by
  have hn (k : ℕ) : (closure (C.tail k)).Nonempty :=
    ⟨C.sample k 0,subset_closure ⟨k,le_rfl,0,rfl⟩⟩
  have hd (k : ℕ) : closure (C.tail (k+1)) ⊆ closure (C.tail k) := by
    apply closure_mono
    rintro p ⟨n,hn,h⟩
    exact ⟨n,by omega,h⟩
  exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    hd hn isClosed_closure.isCompact (fun _ => isClosed_closure)).to_subtype

instance compactSpace : CompactSpace C.omegaSpace :=
  isCompact_iff_compactSpace.mp C.closed.isCompact

abbrev system := move.Restricted _ C.stable


theorem transfer {D : Set Word} (h : IsClosed D) (k : ℕ)
    (he : ∀ n ≥ k, ∀ x, C.sample n x ∈ D) (p : C.omegaSpace) :
    p.val ∈ D := by
  have ht : C.tail k ⊆ D := by
    rintro _ ⟨n,hn,x,rfl⟩
    exact he _ hn _
  exact closure_minimal ht h (mem_iInter.mp p.property k)


end Ladder

end Katznelson.Glasner
end
