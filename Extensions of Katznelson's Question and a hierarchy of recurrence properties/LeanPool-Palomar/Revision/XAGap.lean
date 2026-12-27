module
public import Revision.XATransfer

/-! A closed set of all gaps between two translated limits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [T2Space B] {u v : Transform A B} {d : ℕ} {p : A → B}

variable [CompactSpace B]
def gaps (p : A → B) : Set (A → B) :=
  (fun z : (A → B) × (A → B) => z.1 - z.2) '' (orbit p ×ˢ orbit p)

theorem gaps_closed (p : A → B) : IsClosed (gaps p) := by
  have h : IsCompact (orbit p) := isClosed_closure.isCompact
  exact ((h.prod h).image (continuous_fst.sub continuous_snd)).isClosed

theorem gap_orbit (p : A → B) (a : A) : orbit (inc a p) ⊆ gaps p := by
  apply closure_minimal _ (gaps_closed p)
  rintro _ ⟨b,rfl⟩
  exact ⟨(shift (b+a) p,shift b p),⟨shift_orbit _ _,shift_orbit _ _⟩,
    by ext; simp [shift,inc_def,add_assoc]⟩

theorem act_gap (h : Fits d p) {c : A → B} (hc : c = fun _ => c 0)
    (he : c ∈ gaps p) : p + c ∈ orbit p := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,he⟩ := he
  rw [hc]
  exact between h hy hx (he.trans hc)


end Katznelson.Additive
end
