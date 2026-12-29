module
public import Katznelson.RouteCount

/-! Profile probabilities by their clopen coordinates. Compactness makes finite additivity sufficient. -/
@[expose] public section
noncomputable section
namespace Katznelson.Belief
open Set Filter Topology Function TopologicalSpace Routing

abbrev Event := Clopens Profile
abbrev Weight := Event → ℝ

def Legal (S : Set Profile) (x : Weight) :=
  (∀ C, x C ∈ Icc 0 1) ∧ x ⊤ = 1 ∧ (∀ C : Event, Disjoint (C:Set Profile) S → x C = 0) ∧
    ∀ C D : Event, x C = x (C ⊓ D) + x (C ⊓ Dᶜ)

abbrev Law (S : Set Profile) := {x : Weight // Legal S x}

/-- Compact clopens are finite unions of basic opens from a countable base. -/
instance countEvents : Countable Event := by
  have hh (s : Event) : ∃ t : Finset (countableBasis Profile),
      s.carrier = (SetLike.coe t).sUnion :=
    eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _ (isBasis_countableBasis Profile)
      s.carrier s.2.1.isCompact s.2.2
  let F (c : Event) := (hh c).choose
  have hi : Injective F := by
    intro c d e
    ext1
    change c.carrier = d.carrier
    change (hh c).choose = (hh d).choose at e
    rw [(hh c).choose_spec,(hh d).choose_spec,e]
  exact hi.countable

theorem closed_all {ι : Sort*} {Q : Weight → ι → Prop}
    (h : ∀ i, IsClosed {x | Q x i}) : IsClosed {x | ∀ i, Q x i} := by
  rw [show {x | ∀ i, Q x i} = ⋂ i, {x | Q x i} by ext; simp]
  exact isClosed_iInter h

instance compact (S : Set Profile) : CompactSpace (Law S) := by
  apply (isCompact_iff_compactSpace (s:={x | Legal S x})).mp
  let B := {x : Weight | ∀ C, x C ∈ Icc 0 1}
  have hc : IsCompact B := isCompact_pi_infinite (fun _ => isCompact_Icc)
  refine hc.of_isClosed_subset ?_ (fun x (h : Legal S x) => h.1)
  exact hc.isClosed.inter ((isClosed_eq (continuous_apply _) continuous_const).inter
    ((closed_all fun C => closed_all fun _ =>
      isClosed_eq (continuous_apply C) continuous_const).inter
    (closed_all fun C => closed_all fun D =>
      isClosed_eq (continuous_apply C)
        ((continuous_apply (C ⊓ D)).add (continuous_apply (C ⊓ Dᶜ))))))

end Katznelson.Belief
end
