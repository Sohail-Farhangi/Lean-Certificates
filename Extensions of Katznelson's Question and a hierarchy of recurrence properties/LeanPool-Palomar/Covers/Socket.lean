module
public import Covers.Feed
public import Covers.Indexing

/-! Streams for the two answers and the uniquely assigned injection at each physical endpoint. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion

abbrev Socket := Σ i, Fin (width i)
abbrev Key := Option (ℕ ⊕ Bool × Socket)
abbrev Panel := Key → Spin
abbrev Gates := Bool → Socket → Bud

def channel (b : Bool) (v : Socket) : Key := some (.inr (b,v))
def bus (u : ℕ) : Key := some (.inl u)
def port (v : Socket) (l : ℕ) := tag v.1 l v.2

theorem port_eq {v w : Socket} {i j : ℕ} (h : port v i = port w j) :
    v = w ∧ i = j := by
  obtain ⟨k,b⟩ := v
  obtain ⟨l,c⟩ := w
  obtain ⟨he,hb,hl⟩ := tag_injective h
  change k = l at he
  subst l
  exact ⟨congrArg (Sigma.mk k) (Fin.ext hb),hl⟩

def four : Iris.Order := ⟨4,by decide⟩
def degree : ℕ → Iris.Order
  | 0 => four
  | t+1 => up (up (bundle (width t) (degree t)).s)

def pack (t : ℕ) := bundle (width t) (degree t)
def inside (t : ℕ) := (pack t).s

theorem degree_succ (t : ℕ) : degree (t+1) = up (up (inside t)) := by
  rw [degree]; rfl

def gear (t : ℕ) := twist (degree t).val 1
def tooth (t : ℕ) := twist (inside t).val 1
def tip (t : ℕ) := up (inside t)

def roll (t : ℕ) (x : Spin) := Iris.lower (tip t) x
def drop (t : ℕ) (x : Spin) := Iris.lower (inside t) (roll t x)

theorem roll_eq (t : ℕ) (x : Spin) :
    roll t (gear (t+1)*x) = twist (tip t).val 1 * roll t x := by
  rw [gear,degree_succ]
  exact lower_turn _ _ _

theorem drop_eq (t : ℕ) (x : Spin) :
    drop t (gear (t+1)*x) = tooth t * drop t x := by
  rw [drop,roll_eq]
  exact lower_turn _ _ _

end Katznelson.Watch
end
