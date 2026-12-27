module
public import Revision.XETails

/-! The closed distal factor determined by all progression contexts of a prescribed collection of arities. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

def Agree (T : System X) (D : Set ℕ) (x y : X) :=
  ∀ (I : Type) [Fintype I] (u : I → ℤ), Fintype.card I ∈ D →
    (∀ i, u i ≠ 0) → tail (lines T u) x = tail (lines T u) y

theorem closed_agree (hm : T.Minimal) (D : Set ℕ) :
    IsClosed {w : X × X | Agree T D w.1 w.2} := by
  simp only [Agree,Set.ofPred_forall]
  exact isClosed_iInter fun I => isClosed_iInter fun _ => isClosed_iInter fun u =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => (context u hm).closed

def station (hm : T.Minimal) (D : Set ℕ) : Kin T where
  r := Agree T D
  eqv := ⟨fun _ _ _ _ _ _ => rfl,fun h I _ u e f => (h I u e f).symm,
    fun h h' I _ u e f => (h I u e f).trans (h' I u e f)⟩
  closed := closed_agree hm D
  keep m _ _ h I _ u e f := equal_tails u (Hull.step T m) (h I u e f)


end Katznelson.Progression
end
