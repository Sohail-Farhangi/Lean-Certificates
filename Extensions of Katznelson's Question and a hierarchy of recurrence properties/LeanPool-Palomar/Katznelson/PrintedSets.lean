module
public import Katznelson.PrintedArchive
public import Katznelson.ExampleSets

/-! Using the precise batch lengths in the printed prescriptions and discarding the surplus records. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset


open Routing
variable {S : Set Profile} (P : Plan S)

def exactRecords := retained P schedule ((Refresh.layout assemble).deck.D assemble)
def exactSet := (exactRecords P).forbidden

theorem exact_subset : exactSet P ⊆ distances P := subset_forbidden P _ _

/-- The complete layout supplies a binary obstruction for the larger
distance set. The lower bound is proved anew on the restricted archive. -/
theorem exact_prescription (ho : OrderedSlots P) (hc : IsClosed S) :
    Prescribes (exactSet P) S := by
  obtain ⟨h0,_,Y,⟨hy,hn⟩,he⟩ := Layout.conclude P (Refresh.layout assemble)
    schedule hc (Refresh.moments P schedule)
  have hz : 0 ∉ exactSet P := fun h => h0 (exact_subset P h)
  refine ⟨hz,?_,Y,⟨hy,?_⟩,he⟩
  · intro X τ c m a b ne T hm hbad
    exact force_cardinal (D := exactRecords P) hm hbad hz repeats Routing.total
      (retained_available P schedule ((Refresh.layout assemble).deck.D assemble) ho)
  · rintro ⟨r,hr,hp,hh⟩
    exact hn ⟨r,exact_subset P hr,hp,hh⟩

theorem proper_size {m : ℕ} {j : Fin (countAt S (m+1))} (hn : S.Nonempty) (i : ℕ) :
    active S (slot S m j) i ↔ i < m+1 := by
  refine ⟨?_,fun hi => ⟨m,j,rfl,hi⟩⟩
  rintro ⟨l,k,h,hi⟩
  have he := same_stage hn (i := j) (j := k) (Nat.add_right_cancel (show
    initial S m + j.val + 2 = initial S l + k.val + 2 from h))
  exact he.symm ▸ hi

end Katznelson.Examples
end
