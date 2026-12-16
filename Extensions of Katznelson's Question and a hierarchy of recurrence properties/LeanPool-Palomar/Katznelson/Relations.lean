module
public import Katznelson.Dictionary

/-! Section 14: graphs of integer powers and their closed tail relations.
We count questions from zero. Keeping a record's endpoints prevents
a later approximation from being chosen too early. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Set Topology

structure Record where
  d : ℤ
  first : ℕ
  last : ℕ
  bit : Bool
  lt : first < last

structure Archive where
  question : ℕ → ℕ
  records : Set Record

namespace Archive
variable (D : Archive)

def Compatible (a b : Record) : Prop :=
  a ∈ D.records ∧ b ∈ D.records ∧ a.last < b.first ∧
    D.question a.first = D.question b.first ∧ a.bit ≠ b.bit

def forbidden : Set ℕ :=
  {n | ∃ a b, D.Compatible a b ∧ n = (a.d - b.d).natAbs}

def Has (k : ℕ) (bit : Bool) (u : ℕ) (d : ℤ) : Prop :=
  ∃ a ∈ D.records, D.question a.first = k ∧ a.bit = bit ∧ u ≤ a.first ∧ a.d = d

variable {X : Type} [TopologicalSpace X] (T : System X)

def powers (k : ℕ) (bit : Bool) (u : ℕ) : Set (X × X) :=
  {z | ∃ d, D.Has k bit u d ∧ T d z.1 = z.2}

def relation (k : ℕ) (bit : Bool) : Set (X × X) :=
  ⋂ u : ℕ, closure (D.powers T k bit u)

theorem relation_closed (k : ℕ) (bit : Bool) : IsClosed (D.relation T k bit) :=
  isClosed_iInter fun _ => isClosed_closure

theorem relation_invariant (k : ℕ) (bit : Bool) (i : ℤ) :
    MapsTo (fun z => (T i z.1,T i z.2)) (D.relation T k bit) (D.relation T k bit) := by
  intro z hz
  refine mem_iInter.mpr fun u => ?_
  have h : MapsTo (fun z => (T i z.1,T i z.2)) (D.powers T k bit u) (D.powers T k bit u) := by
    rintro ⟨x,y⟩ ⟨d,hd,he⟩
    change T d x = y at he
    exact ⟨d,hd,(T.commute d i x).trans (congrArg (T i) he)⟩
  exact h.closure (((T.cont i).comp continuous_fst).prodMk
    ((T.cont i).comp continuous_snd)) (mem_iInter.mp hz u)

theorem approximate {k : ℕ} {bit : Bool} {x y : X} {V U : Set X}
    (h : (x,y) ∈ D.relation T k bit) (hv : IsOpen V) (hu : IsOpen U)
    (hx : x ∈ V) (hy : y ∈ U) (u : ℕ) :
    ∃ a ∈ D.records, D.question a.first = k ∧ a.bit = bit ∧ u ≤ a.first ∧
      ∃ z ∈ V, T a.d z ∈ U := by
  obtain ⟨⟨z,w⟩,⟨hz,hw⟩,d,⟨a,ha,ho,hb,hl,rfl⟩,he⟩ :=
    mem_closure_iff.mp (mem_iInter.mp h u) _ (hv.prod hu) ⟨hx,hy⟩
  exact ⟨a,ha,ho,hb,hl,z,hz,show T a.d z ∈ U from (show T a.d z = w from he).symm ▸ hw⟩
end Archive

end Katznelson
end
