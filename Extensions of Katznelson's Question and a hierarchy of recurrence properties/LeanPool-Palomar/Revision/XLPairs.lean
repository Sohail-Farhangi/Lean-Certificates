module
public import Revision.RStep

/-! The converging graph hypotheses in Lemma 16.2(1) imply the finite-color selection condition. The two graphs may have different vertex sets and colorings. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

variable {G D : Type} [Group G] [TopologicalSpace G] [Group D]
    {T J : G} {φ : D →* G}

structure Labeled (D : Type) where
  V : Type
  [fin : Fintype V]
  E : V → V → Prop
  label : V → D

def Labeled.Above (A : Labeled D) (q : ℕ) :=
  ∀ c : A.V → Fin q, ∃ a b, A.E a b ∧ c a = c b

def Labeled.arc (A : Labeled D) (a b : A.V) := A.label b * (A.label a)⁻¹

def JointEdges (A B : ℕ → Labeled D) (φ : D →* G) (J : G) :=
  ∀ U ∈ 𝓝 J, ∀ᶠ n in atTop, ∀ a b, (A n).E a b → ∀ c d, (B n).E c d →
    φ ((A n).arc a b * (B n).arc c d) ∈ U

theorem pairs_of_edges (A B : ℕ → Labeled D)
    (ha : ∀ q, ∀ᶠ n in atTop, (A n).Above q)
    (hb : ∀ q, ∀ᶠ n in atTop, (B n).Above q)
    (hc : JointEdges A B φ J) : Pairs φ J := by
  intro U hu q _ c
  obtain ⟨n,hA,hB,hC⟩ := ((ha q).and ((hb q).and (hc U hu))).exists
  obtain ⟨a,b,hab,he⟩ := hA (c ∘ (A n).label)
  obtain ⟨d,e,hde,hf⟩ := hB (c ∘ (B n).label)
  exact ⟨_,_,_,_,he,hf,hC a b hab d e hde⟩


end Katznelson.Lifting
end
