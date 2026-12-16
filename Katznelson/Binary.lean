module
public import Katznelson.Factor
public import Katznelson.Dictionary

/-! Minimal binary models. The cylinder at coordinate zero and the exact
set of shifts of a finite cover are retained in the statements. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Set TopologicalSpace

abbrev Bits := ℤ → Bool
abbrev σ := System.shift Bool

structure Binary where
  states : Set Bits
  ne : states.Nonempty
  closed : IsClosed states
  stable : σ.Invariant states
  minimal : (σ.Restricted states stable).Minimal

namespace Binary
variable (Y : Binary)
instance : Nonempty Y.states := Y.ne.to_subtype
instance : CompactSpace Y.states := isCompact_iff_compactSpace.mp Y.closed.isCompact

abbrev act := σ.Restricted Y.states Y.stable
def one : Set Y.states := {y | y.val 0 = true}

theorem clopen : IsClopen Y.one := by
  have h : Continuous (fun y : Y.states => y.val 0) :=
    (continuous_apply (0 : ℤ)).comp continuous_subtype_val
  exact ⟨IsClosed.preimage h (isClosed_discrete {true}),IsOpen.preimage h (isOpen_discrete {true})⟩

def Avoids (R : Set ℕ) : Prop := Y.one.Nonempty ∧ ¬ Y.act.Returns R Y.one
def Four : Prop := ∀ x : Y.states, ∃ i : Fin 4, Y.act i.val x ∈ Y.one
def Strict : Prop := ∃! μ, Y.act.InvariantLaw μ

end Binary

namespace System
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def prod (T : System X) (S : System Y) : System (X × Y) where
  run i := Prod.map (T i) (S i)
  zero _ := Prod.ext (T.zero _) (S.zero _)
  add _ _ _ := Prod.ext (T.add _ _ _) (S.add _ _ _)
  cont _ := (T.cont _).prodMap (S.cont _)

end System

end Katznelson
end
