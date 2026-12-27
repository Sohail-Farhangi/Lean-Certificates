module
public import Revision.JTransfer
public import Revision.Boundaries

/-! §1.6. Formulation of the open problem and the two elementary implications noted after it. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper.Threshold
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Lifting

def Multiple (P : Set Profile) (R : Set ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] (T : System X),
    T.Minimal → ¬ Nonempty (P ↪ T.Boundary) → OpenReturns R T

def Realization (P : Set Profile) (R : Set ℕ) : Prop :=
  ∃ Y : Binary, Y.Avoids R ∧ Nonempty (P ≃ₜ Y.act.Boundary)

/-- Open for general P. This is a proposition and not a postulate. -/
def conjecture1_2 : Prop :=
  ∀ P : Set Profile, P.Nonempty → IsClosed P →
    ∃ R : Set ℕ, 0 ∉ R ∧ Multiple P R ∧ Realization P R

theorem necessary {P : Set Profile} {R : Set ℕ} (h : Multiple P R) : Necessary R P := by
  intro X _ _ _ _ _ _ T hm hn
  by_contra hs
  apply hn
  intro U hu hne
  obtain ⟨t,ht,hp,x,hx,hy⟩ := h T hm hs U hu hne 1 (fun _ => id) (fun _ => Admissible.var) 0
  exact ⟨t,ht,hp,x,hx,hy 0⟩

theorem vacuous {P : Set Profile} (hp : P.Subsingleton) (R : Set ℕ) : Multiple P R := by
  intro X _ _ _ _ _ _ T _ ht
  obtain ⟨μ,hμ⟩ := T.ergodic_exists
  exact False.elim (ht ⟨⟨fun _ => ⟨μ,hμ⟩, fun x y _ => Subtype.ext (hp x.property y.property)⟩⟩)

end Katznelson.Paper.Threshold
end
