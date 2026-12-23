module
public import Katznelson.Descent

@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p : ℕ} [NeZero p]

abbrev Wall (m p : ℕ) := Fin m → ZMod p → ZMod p

def rotate (g : ZMod p) (x : Wall m p) : Wall m p := fun i t => x i (t+g) + g

def rotors (m p : ℕ) : Cyclic (Wall m p) p where
  S := rotate
  zeroS := by intro x; funext i t; simp [rotate]
  addS := by intro a b x; funext i t; simp only [rotate,add_assoc,add_comm b a]

def Defect (l : List (Wall m p)) (i : Fin m) (t : ZMod p) : Prop :=
  ∃ x ∈ l, ∃ y ∈ l, x i t ≠ y i (t+1)

open Classical in
def faults (l : List (Wall m p)) : Finset (Fin m × ZMod p) :=
  univ.filter fun a => Defect l a.1 a.2

@[simp] theorem fault_iff {l : List (Wall m p)} {i : Fin m} {t : ZMod p} :
    (i,t) ∈ faults l ↔ Defect l i t := by simp [faults]

def fits (k : ℕ) (l : List (Wall m p)) : Prop := (faults l).card ≤ 3*k

omit [NeZero p] in
theorem defect_sh (l : List (Wall m p)) (i : Fin m) (t g : ZMod p) :
    Defect ((rotors m p).sh g l) i t ↔ Defect l i (t+g) := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨x,ex,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,ey,rfl⟩ := List.mem_map.mp hy
    refine ⟨x,ex,y,ey,?_⟩
    simpa [rotors,rotate,show t+1+g=t+g+1 by abel] using h
  rintro ⟨x,hx,y,hy,h⟩
  refine ⟨rotate g x,List.mem_map_of_mem hx,rotate g y,List.mem_map_of_mem hy,?_⟩
  simpa [rotate,show t+1+g=t+g+1 by abel] using h

theorem fits_sh {k : ℕ} {l : List (Wall m p)} (h : fits k l) (g : ZMod p) :
    fits k ((rotors m p).sh g l) := by
  apply le_trans _ h
  apply card_le_card_of_injOn (fun a : Fin m × ZMod p => (a.1,a.2+g))
  · rintro ⟨i,t⟩ ht
    exact fault_iff.mpr ((defect_sh l i t g).mp (fault_iff.mp ht))
  rintro ⟨i,t⟩ _ ⟨j,s⟩ _ h
  simpa using h

theorem fits_face {k : ℕ} {l u : List (Wall m p)} (h : fits k l) (e : List.Sublist u l) :
    fits k u := by
  refine (card_le_card ?_).trans h
  rintro ⟨i,t⟩ ht
  obtain ⟨x,hx,y,hy,hne⟩ := fault_iff.mp ht
  exact fault_iff.mpr ⟨x,e.subset hx,y,e.subset hy,hne⟩

theorem fits_zero (k : ℕ) (l : List (Wall m p)) (h : ∀ y ∈ l, y = 0) : fits k l := by
  have he : faults l = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,t⟩ ht
    obtain ⟨x,hx,y,hy,hne⟩ := fault_iff.mp ht
    exact hne (by rw [h x hx,h y hy]; rfl)
  simp [fits,he]

end Katznelson.Hamming
end
