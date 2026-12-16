module
public import Katznelson.GrayAll

/-! The whole randomizing digit: exact Cartesian product of arbitrary independent noise and all tags, with constant multiplicity. Padding keeps even a tiny table above the carry-test threshold. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gray
open Finset Carry

variable (X : Type) [Fintype X]

def radix := Fintype.card (X × Fin 101) * key.n

def grid : Fin (radix X) ≃ (X × Fin 101) × Tags × key.R :=
  finProdFinEquiv.symm.trans ((Fintype.equivFin (X × Fin 101)).symm.prodCongr address)

variable [Nonempty X]

theorem big : 100 < (radix X : ℤ) := by
  have h := key.pos
  have h₁ := Fintype.card_pos (α:=X)
  have h₂ := Nat.le_mul_of_pos_right (Fintype.card (X × Fin 101)) h
  rw [Fintype.card_prod,Fintype.card_fin] at h₂
  unfold radix
  rw [Fintype.card_prod,Fintype.card_fin]
  omega

def digit (i : ℤ) : Fin (radix X) :=
  if h : i.toNat < radix X then ⟨i.toNat,h⟩ else ⟨0,by have := big X; omega⟩

theorem repr {i : ℤ} (ha : 0 ≤ i) (hb : i < radix X) :
    ((digit X i).val:ℤ) = i := by
  rw [digit,dite_eq_left (by omega : i.toNat < radix X)]
  exact Int.toNat_of_nonneg ha

theorem inverse (j : Fin (radix X)) : digit X j.val = j :=
  Fin.ext (by exact_mod_cast repr X (i:=j.val) (by omega) (by omega))

def data (i : ℤ) : X := (grid X (digit X i)).1.1
def mark (i : ℤ) : Tags := (grid X (digit X i)).2.1

theorem quiet : Quiet (radix X) (mark X) := by
  have h := big X
  apply quiet_extra
  · have h₀ := repr X (i:=0) le_rfl (by omega)
    have h₁ := repr X (i:=(radix X:ℤ)-1) (by omega) (by omega)
    obtain ⟨_,ha,_,hb⟩ := corners (m:=Fintype.card (X × Fin 101)) (n:=key.n)
      (a:=digit X ((radix X:ℤ)-1)) (b:=digit X 0) (show _ = radix X by omega) (by omega)
    exact ends _ _ ha hb
  intro i hi hi' z
  have ha := repr X hi (by omega)
  have hb := repr X (i:=i+1) (by omega) hi'
  rcases Gray.next (m:=Fintype.card (X × Fin 101)) (n:=key.n)
      (a:=digit X i) (b:=digit X (i+1)) (by omega) with ⟨_,hs⟩|⟨_,he,hf⟩
  · exact jump _ _ hs z
  have hg : mark X i = mark X (i+1) := ends _ _ he hf
  simp [hg,ink]

end Katznelson.Gray
end
