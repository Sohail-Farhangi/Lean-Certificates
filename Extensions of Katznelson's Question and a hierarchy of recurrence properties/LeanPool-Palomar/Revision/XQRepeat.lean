module
public import Revision.XQCanopy
public import Revision.XQArchive

/-! A repeated color gives a solution. A fresh color strictly increases the number of recorded translates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W Z : Set X}
    {F P : Finset Pol} {d : ℕ} {x y : X} {L : Finset ℤ} {B : Logbook} {l i n : ℤ}

theorem success (hc : Canopy T F V W L Z)
    (hy : saved T F P V L Z l B y) (hi : i ∈ B.image Prod.fst) (he : T i y ∈ V 0) :
    Win T F P V W l := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hi,h⟩ := hy.1 _ ha
  refine ⟨_,h,T a.1 y,⟨he,hc.inW _ hi _ hy.2.2.1⟩,hy.2.1 a ha,?_⟩
  intro q hq
  rw [← T.add,add_comm,T.add]
  exact hc.inW _ hi _ (hy.2.2.2 a ha q hq)

theorem count_grow (hi : i ∉ B.image Prod.fst) :
    ((growLog B i n).image Prod.fst).card = (B.image Prod.fst).card + 1 := by
  have he : (growLog B i n).image Prod.fst = insert i (B.image Prod.fst) := by
    rw [growLog,Finset.image_insert,Finset.image_image]
    rfl
  rw [he,Finset.card_insert_of_notMem hi]

theorem keep_times (hy : saved T F P V L Z l B y) (hi : i ∈ L)
    (hn : l ≤ n) (hm : 0 ≤ n) : ∀ a ∈ growLog B i n, a.1 ∈ L ∧ l ≤ a.2 := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact ⟨hi,hn⟩
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨(hy.1 b hb).1,(hy.1 b hb).2.trans (le_add_of_nonneg_right hm)⟩


end Katznelson.Progression
end
