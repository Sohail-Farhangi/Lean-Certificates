module
public import Revision.UOrdered
public import Revision.GInverse

/-! Reindexing configurations and shifting the lattice. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
variable (A : Register) {K : Type}

abbrev Array (A : Register) (K : Type) := A.Row → K

def twist (t : ℤ) (x : Array A K) : Array A K := fun r => x (A.move t r)
def shift (a : A.Row) (x : Array A K) : Array A K := fun r => x (r+a)

theorem interchange (a : A.Row) (t : ℤ) (x : Array A K) :
    shift A a (twist A t x) = twist A t (shift A (A.move t a) x) := by
  ext1 r
  simp only [shift,twist,map_add]

variable [TopologicalSpace K]
theorem twist_cont (t : ℤ) : Continuous (twist A (K:=K) t) :=
  continuous_pi fun _ => continuous_apply _
theorem shift_cont (a : A.Row) : Continuous (shift A (K:=K) a) :=
  continuous_pi fun _ => continuous_apply _

def turn (p : Ultra) (E : Set (Array A K)) : Set (Array A K) :=
  reach p (fun t => twist A t '' E)

theorem turn_closed (p : Ultra) (E : Set (Array A K)) : IsClosed (turn A p E) :=
  reach_closed _ _

theorem turn_sub (p : Ultra) {E F : Set (Array A K)} (h : E ⊆ F) :
    turn A p E ⊆ turn A p F :=
  reach_mono (Eventually.of_forall fun _ => Set.image_mono h)

theorem turn_nonempty [CompactSpace K] (p : Ultra) {E : Set (Array A K)} (h : E.Nonempty) :
    (turn A p E).Nonempty := reach_nonempty (Eventually.of_forall fun _ => h.image _)

def Steady (E : Set (Array A K)) := ∀ a : A.Row, ∀ x ∈ E, shift A a x ∈ E

theorem steady_turn (p : Ultra) {E : Set (Array A K)} (h : Steady A E) :
    Steady A (turn A p E) := by
  intro a x hx U hu
  filter_upwards [hx _ ((shift_cont A a).continuousAt hu)] with t ⟨y,⟨z,hz,he⟩,hy⟩
  subst y
  exact ⟨_,⟨_,h _ _ hz,(interchange A a t z).symm⟩,hy⟩

end RegisterAction

end Katznelson.Lifting
end
