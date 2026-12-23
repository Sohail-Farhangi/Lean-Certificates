module
public import Witness.Degree
public import Mathlib.Data.Multiset.DershowitzManna
/-! Exhaustion induction. A tag of index d stands for a *bound* d+1,
and a leading term modulo degree d, not necessarily an actual leading
term. Thus loss of degree or merger of classes never causes problems. -/
@[expose] public section
namespace Witness.PET
open Finset
variable {G : Type} [AddCommGroup G]

abbrev Tag (G : Type) := ℕ × MapB G
def Carries (s : Block) (a : Tag G) (p : MapB G) : Prop :=
  p ∅ = 0 ∧ Deg s (a.1+1) p ∧ Deg s a.1 (p - a.2)

def Covers (s : Block) (w : Multiset (Tag G)) (P : Set (MapB G)) : Prop :=
  ∀ p ∈ P, ∃ a ∈ w, Carries s a p

def shift (u p : MapB G) (D : Block) : MapB G := fun F => p (D ∪ F) - p D - u F
def move (u : MapB G) (a : Tag G) : Tag G := (a.1, a.2 - u)
abbrev weight (w : Multiset (Tag G)) := w.map Prod.fst

variable {s t D : Block} {u p : MapB G} {a b : Tag G} {P : Set (MapB G)}
  {w : Multiset (Tag G)}

theorem Covers.pivot (h : Covers s w P) (hne : P.Nonempty) :
    ∃ u : MapB G, ∃ b ∈ w, Carries s b u ∧
      ∀ p ∈ P, ∀ a ∈ w, Carries s a p → b.1 ≤ a.1 := by
  classical
  have he : ∃ d : ℕ, ∃ p ∈ P, ∃ a ∈ w, Carries s a p ∧ a.1 = d := by
    obtain ⟨p,hp⟩ := hne
    obtain ⟨a,ha,ht⟩ := h p hp
    exact ⟨_,p,hp,a,ha,ht,rfl⟩
  obtain ⟨p,_,a,ha,hap,e⟩ := Nat.find_spec he
  refine ⟨p,a,ha,hap,?_⟩
  intro q hq c hc hqc
  rw [e]
  exact Nat.find_min' he ⟨q,hq,c,hc,hqc,rfl⟩

theorem shift_zero (hu : u ∅ = 0) : shift u p D ∅ = 0 := by simp [shift,hu]

theorem mixed (ht : s ⊆ t) (hD : D ⊆ t) (hd : Disjoint D s)
    (h : Carries s a p) :
    Deg t a.1 (fun F => p (D ∪ F) - p D - p F) := by
  have hx := (h.2.1 D hd).tail (union_subset ht hD)
  refine (hx.sub (Deg.const (p D))).congr ?_
  intro E _
  simp only [Pi.sub_apply,jump]
  abel

theorem shift_other (ht : s ⊆ t) (hD : D ⊆ t) (hd : Disjoint D s)
    (hu : Carries s b u) (h : Carries s a p) (hle : b.1 ≤ a.1) :
    Carries t (move u a) (shift u p D) := by
  refine ⟨shift_zero hu.1, ?_, ?_⟩
  · have hh := (h.2.1.translate hd).tail (union_subset ht hD)
    exact (hh.sub (Deg.const (p D))).sub ((hu.2.1.tail ht).mono (Nat.succ_le_succ hle))
  · refine ((mixed ht hD hd h).add (h.2.2.tail ht)).congr ?_
    intro E _
    simp only [Pi.add_apply,Pi.sub_apply,move,shift]
    abel

theorem shift_pivot (ht : s ⊆ t) (hD : D ⊆ t) (hd : Disjoint D s)
    (hu : Carries s a u) (h : Carries s a p) :
    Deg t a.1 (shift u p D) := by
  refine ((mixed ht hD hd h).add ((h.2.2.sub hu.2.2).tail ht)).congr ?_
  intro E _
  simp only [Pi.add_apply,Pi.sub_apply,shift]
  abel

theorem lighter (w : Multiset (Tag G)) (b : Tag G) (u : MapB G) (v : Multiset (Tag G))
    (h : ∀ a ∈ v, a.1 < b.1) :
    Multiset.IsDershowitzMannaLT (weight (w.map (move u) + v)) (weight (b ::ₘ w)) := by
  refine ⟨weight w,weight v,{b.1},Multiset.singleton_ne_zero _,?_,?_,?_⟩
  · simp only [weight,Multiset.map_add,Multiset.map_map]
    rfl
  · simp [weight,add_comm]
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hy
    exact ⟨_,Multiset.mem_singleton_self _, h a ha⟩

end Witness.PET
