module
public import Katznelson.Hierarchy

/-! The cover implications and their fixed-q converse in Sections 1 and 2. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


variable {R : Set ℕ} {q : ℕ}

/-- The cover uses q different sets, with no demand that each member
be nonempty. The union is the nonempty space. -/
def coverFails (R : Set ℕ) (q : ℕ) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
    (_ : Nonempty X) (T : System X), T.Minimal ∧ ∃ U : Fin q → Set X,
    (∀ j, IsOpen (U j)) ∧ (∀ x, ∃ j, x ∈ U j) ∧ (∀ j, ¬ T.Returns R (U j))

theorem fixed_colors : Colorable R q ↔ coverFails R q := by
  constructor
  · intro h
    obtain ⟨Y,hn,hc,hi,hmin,h⟩ := h.witness
    exact ⟨Y,inferInstance,isCompact_iff_compactSpace.mp hc.isCompact,
      inferInstance,hn.to_subtype,(System.shift (Fin q)).Restricted Y hi,hmin,h⟩
  rintro ⟨X,τ,c,m,e,T,_,U,_,hc,hb⟩
  by_contra he
  obtain ⟨i,hi⟩ := System.cover_return (T := T) he U hc
  exact hb i hi

/-- The two cover consequences of Proposition 1.1, even for sets
that have not been assumed open. -/
theorem three_cover {X : Type} [TopologicalSpace X] [Nonempty X] (T : System X)
    (h : Bohr R) (hq : q ≤ 3) :
    (∀ U : Fin q → Set X, (∀ x, ∃ i, x ∈ U i) → ∃ i, T.Returns R (U i)) ∧
    (∀ V : Set X, T.Cover q V → T.Returns R V) :=
  ⟨fun _ hc => System.cover_return (h.no_three hq) _ hc,
    fun _ hc => System.cover_translate_return (h.no_three hq) hc⟩

theorem top_bohr (h : TopRec R) : Bohr R :=
  Rotations.from_test (Rotations.tr_one
    (finite_intersection.mp (count_then_fin (top_then_count h)) 1 le_rfl))

end Katznelson.Paper
end
