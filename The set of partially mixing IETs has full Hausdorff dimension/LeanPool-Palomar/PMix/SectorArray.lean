module

public import PMix.SectorCorner
public import PMix.SectorCycle
public import Mathlib.Algebra.Order.Ring.InjSurj

/-! # An array of corner points determines all component actions -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {L : Subfield ℝ} {r : L}
    {n : ℕ} [NeZero n] {H V : Axis L g}

scoped instance orderedShifts (K : Subfield ℝ) : IsStrictOrderedRing K :=
  Function.Injective.isStrictOrderedRing Subtype.val rfl rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) .rfl .rfl

scoped instance archShifts (K : Subfield ℝ) : Archimedean K where
  arch x y hy := by
    obtain ⟨n,hn⟩ := Archimedean.arch (x : ℝ) (y := (y:ℝ)) hy
    refine ⟨n,?_⟩
    change (x : ℝ) ≤ ((n • y : K) : ℝ)
    simpa using hn

def turn (H V : Axis L g) (t : Boxes r) := box H V t.1.val t.2.val

structure Corners (H V : Axis L g) (r : L) (p : Corner r → Fin n → X) : Prop where
  pos : 0 < r
  odd : Odd n
  unique : ∀ x y i j, p x i = p y j → x = y ∧ i = j
  hit : ∀ (t : Boxes r) x, covers t x → ∀ i, turn H V t (p x i) = p x (i+2)
  miss : ∀ t : Boxes r, ∀ a, (∀ x, covers t x → ∀ i, a ≠ p x i) → turn H V t a = a

namespace Corners
variable {p : Corner r → Fin n → X} (h : Corners H V r p) (hm : Moves g)
include h

theorem size (x : Corner r) : (range (p x)).Finite ∧ (range (p x)).ncard = n := by
  refine ⟨finite_range _,?_⟩
  rw [ncard_range_of_injective (show Function.Injective (p x) from
    fun _ _ he ↦ (h.unique _ _ _ _ he).2),Nat.card_fin]

include hm
theorem switch : Switch g (fun x ↦ range (p x)) covers (turn H V) := by
  constructor
  · rintro x y _ ⟨i,rfl⟩ ⟨j,hj⟩
    exact (h.unique _ _ _ _ hj.symm).1
  · exact fun _ ↦ box_act _ _ hm _ _
  · exact fun t a ha ↦ h.miss _ a fun x hx i he ↦ ha x ⟨i,he.symm⟩ hx
  · rintro t x hx _ ⟨i,rfl⟩
    exact ⟨i+2,(h.hit t x hx i).symm⟩
  · exact fun t x hx ↦ two_cyclic h.odd (h.hit t x hx)
  rintro t s x hx hx' _ ⟨i,rfl⟩
  exact (h.hit t x hx i).trans (h.hit s x hx' i).symm

theorem patch (x : Corner r) : range (p x) ∈ patches g n :=
  ⟨(h.switch hm).isolate hm (big_covers h.pos) (split_box h.pos) x,h.size x⟩

def grid (h : Corners H V r p) (hm : Moves g) : Grid L g n :=
  gridOfBoxes H V hm h.pos fun a b ha ha' hb hb' x ↦
    (h.switch hm).same_component hm (big_covers h.pos) (split_box h.pos)
      h.size (⟨a,ha,ha'.le⟩,⟨b,hb,hb'.le⟩) x

end Corners
end PMix.Sectors
