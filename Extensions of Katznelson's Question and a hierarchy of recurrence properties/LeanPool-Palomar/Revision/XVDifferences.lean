module
public import Revision.XBJoint
public import Revision.XKUnique

/-! Projection of the iterated filtered cube difference to a commutative central layer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter
variable {G K B I : Type} [Group G] [TopologicalSpace G] [Group K] [AddCommGroup B]
  [Fintype I] [DecidableEq I]

theorem differences (S : Tower G) (π : G →* K) (j : B → K)
    (hj : ∀ a b, j (a-b) = j a * (j b)⁻¹) (p : R → B) (v : I → R) (x : R)
    {w : Finset I → G} (hw : w ∈ cube S 1 (∅ : Finset I))
    (he : ∀ A : Finset I, π (w A) = j (p (x+∑ i ∈ A, v i)))
    (t : List I) (ht : t.Nodup) :
    ∃ f ∈ cube S 1 t.toFinset, ∀ A : Finset I, Disjoint t.toFinset A →
        π (f (t.toFinset ∪ A)) = j (Additive.walk (t.map v) p (x+∑ i ∈ A, v i)) := by
  induction t with
  | nil =>
    refine ⟨w,hw,fun A _ => ?_⟩
    simpa [Additive.walk] using he A
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp ht
    obtain ⟨f,hf,h⟩ := ih ht
    rw [List.toFinset_cons]
    refine ⟨_, delta_belongs S 1 i hf, fun A ha => ?_⟩
    have hi' : i ∉ t.toFinset := by simpa using hi
    obtain ⟨hA,hd⟩ := Finset.disjoint_insert_left.mp ha
    have he' : (insert i t.toFinset ∪ A).erase i = t.toFinset ∪ A := by
      rw [Finset.insert_union, Finset.erase_insert (by simp [hi',hA])]
    change π (f (insert i t.toFinset ∪ A) * (f ((insert i t.toFinset ∪ A).erase i))⁻¹) = _
    rw [he',map_mul,map_inv,h A hd,Finset.insert_union,← Finset.union_insert,
      h (insert i A) (Finset.disjoint_insert_right.mpr ⟨hi',hd⟩), Finset.sum_insert hA,
      List.map_cons,Additive.walk_cons,Additive.inc_def,hj,add_comm (v i),← add_assoc]


end Katznelson.Layers
end
