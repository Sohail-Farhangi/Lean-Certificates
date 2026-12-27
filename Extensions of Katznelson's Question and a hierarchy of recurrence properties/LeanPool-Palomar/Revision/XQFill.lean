module
public import Revision.XQFocus
public import Revision.XQLow
public import Revision.XQReduction

/-! Once a given weight is available, all lower-degree extra conditions with the base target can be added for free. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

def Available (T : System X) (w : Multiset ℕ) :=
  ∀ M : Multiset Badge, weightOf M = w →
    ∀ F : Finset Pol, Proper F → Covers M F → Rich T F 0

theorem filled (hm : T.Minimal) {M : Multiset Badge} (ha : Available T (weightOf M))
    (hd : 0 < d) (hf : Proper F) (hc : Covers M (above F d)) :
    Rich T F d := by
  let R (w : Multiset ℕ) :=
    ∀ N : Multiset Badge, weightOf N = w → ∀ H : Finset Pol,
      Proper H → Covers M (above H d) → Covers N (below H d) → Rich T H d
  have hr (w : Multiset ℕ) : R w := by
    refine Multiset.wellFounded_isDershowitzMannaLT.induction (C:=R) w ?_
    intro v ih N he H h hH hn
    subst v
    by_cases hu : (below H d).Nonempty
    · obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image _ natDegree hu
      obtain ⟨hg,hb⟩ := lower.mp hp
      apply focus hm h hg (e:=d) (Or.inr ⟨le_rfl,hb⟩) (fun _ _ h' => h'.trans hd)
      intro D
      obtain ⟨J,hj,hk⟩ := reduction (h.part (P:=below H d) (Finset.filter_subset ..)) hn hp hmin D
      exact ih _ hj J rfl _ (chopped _ (h.1 _ hg)) (chop_high hH hb D)
        (fun q hq => hk q (chop_low hb D hq))
    have hv : Covers M H := by
      intro p hp
      exact hH _ (upper.mpr ⟨hp,lt_of_not_ge fun e => hu ⟨p,lower.mpr ⟨hp,e⟩⟩⟩)
    intro V W x ht
    exact ha M rfl H h hv V W x {ht with low := fun p hp h' => ht.low _ hp (h'.trans (Nat.zero_le _))}
  exact hr _ _ rfl F hf hc (badge_list _)


end Katznelson.Progression
end
