module
public import Katznelson.RouteCount

/-! One structural digit will route the high coordinate and an arbitrary tuple of masks at all earlier ranks. No low radix is required to be prime. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

abbrev Prior (A : Fleet) (l : ℕ) := ∀ t : Fin l, (A t.val).C.MasksAt
abbrev Packet (A : Fleet) (l : ℕ) := (A l).C.X × Prior A l

variable {A : Fleet}

theorem Ready.cyclic (h : Ready A) (l : ℕ) : IsAddCyclic (Packet A l) := by
  have dis (s t : ℕ) (he : s ≠ t) :
      (Nat.card (A s).C.X).Coprime (Nat.card (A t).C.MasksAt) ∧
      (Nat.card (A s).C.MasksAt).Coprime (Nat.card (A t).C.MasksAt) := by
    have hc := h.disjoint he
    rw [Frame.mass,Frame.mass,Nat.card_prod,Nat.card_prod,Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_left (m:=_) (n:=_) (k:=Nat.card (A t).C.MasksAt)] at hc
    exact hc.2
  refine AddGroup.isAddCyclic_prod_iff.mpr ⟨(A l).C.high_cycle,
    Dials.cyclic_pi (Y:=fun t : Fin l => (A t.val).C.MasksAt)
      (fun t => (A t.val).C.mask_cycle)
      (fun i j hij => (dis _ _ (Fin.val_ne_of_ne hij)).2),?_⟩
  unfold Prior
  rw [Nat.card_pi]
  apply Nat.Coprime.prod_right
  intro t _
  exact (dis _ _ t.isLt.ne').1

structure Dial (G : Type) [AddCommGroup G] [Fintype G] where
  base : G
  num : G → Fin (Nat.card G)
  hit : ∀ x, (num x).val • base = x

theorem dial {G : Type} [AddCommGroup G] [Fintype G] (h : IsAddCyclic G) :
    Nonempty (Dial G) := by
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α:=G)
  choose n hn hx using fun x => Dials.natural g x (hg x)
  exact ⟨⟨g,fun x => ⟨n x,hn x⟩,hx⟩⟩

def Ready.dial (h : Ready A) (l : ℕ) := Classical.choice (Routing.dial (h.cyclic l))

end Katznelson.Routing
end
