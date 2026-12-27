module
public import Revision.XKZSides

/-! The closed binary shift of independent sets. It need not be minimal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction

variable (R : Set ℕ)
def space := {x : Bits | ∀ n ∈ R, 0 < n → ∀ i, x i = true → x (i+n) ≠ true}

theorem closed : IsClosed (space R) := by
  have he : space R = ⋂ n ∈ R, ⋂ (_ : 0 < n), ⋂ i : ℤ,
      ({x : Bits | x i = true} ∩ {x : Bits | x (i+n) = true})ᶜ := by
    ext x
    simp [space, not_and]
  rw [he]
  apply isClosed_iInter
  intro n
  apply isClosed_iInter
  intro hn
  apply isClosed_iInter
  intro hp
  apply isClosed_iInter
  intro i
  have ho (a : ℤ) : IsOpen {x : Bits | x a = true} :=
    (isOpen_discrete {true}).preimage (show Continuous (fun x : Bits => x a) from continuous_apply _)
  exact ((ho _).inter (ho _)).isClosed_compl

instance : CompactSpace (space R) := isCompact_iff_compactSpace.mp (closed R).isCompact
instance : Nonempty (space R) := ⟨⟨fun _ => false, by simp [space]⟩⟩

theorem stable_space : σ.Invariant (space R) := by
  intro j x hx n hn hp i hi
  change x (i+j) = true at hi
  change x (i+n+j) ≠ true
  rw [add_right_comm]
  exact hx n hn hp _ hi

abbrev act := σ.Restricted (space R) (stable_space R)
def event : Set (space R) := {x | x.val 0 = true}

theorem clopen_event : IsClopen (event R) := by
  have hc : Continuous (fun x : space R => x.val 0) :=
    (continuous_apply (0:ℤ)).comp continuous_subtype_val
  exact ⟨(isClosed_discrete {true}).preimage hc,(isOpen_discrete {true}).preimage hc⟩

def read : space R →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨(event R).indicator (fun _ => 1),
    (clopen_event R).continuous_indicator continuous_const⟩

def vertex (F : Finset ℤ) (hi : Independent (↑F) R) : space R :=
  ⟨word (↑F),by simpa [space,word,Independent] using hi⟩

end Katznelson.Correspondence.Kriz
end
