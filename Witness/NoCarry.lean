module
public import Witness.Radix
public import Witness.Digits

/-! Entry digits 2t+x and summand digits 2+e. The extra 2 makes all
summands positive without changing any parity. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset
variable {h A N : ℕ} {l : ℕ → Mask} {E : Block}

abbrev Copies (h A : ℕ) := Cell h → Fin A

def start (x : Word h) (t : Copies h A) (j : Cell h) := 2*(t j).val + (x j).val
def digit (l : ℕ → Mask) (i : ℕ) (j : Cell h) : ℕ := 2 + ((l i).val j.val).val
def maskAdvance (h : ℕ) (l : ℕ → Mask) (E : Block) (j : Cell h) := ∑ i ∈ E, digit l i j

theorem base_ge (ha : 0 < A) (N : ℕ) : 2 ≤ base A N := by unfold base; omega

theorem start_less (x : Word h) (t : Copies h A) (j : Cell h) :
    start x t j < 2*A := by
  have h₁ := (t j).isLt
  have h₂ := (x j).val_lt
  unfold start
  omega

theorem maskAdvance_le (h : ℕ) (l : ℕ → Mask) (hs : E ⊆ range N) (j : Cell h) :
    maskAdvance h l E j ≤ 3*N := by
  have hc : E.card ≤ N := (card_le_card hs).trans_eq (card_range _)
  calc
    _ ≤ ∑ _i ∈ E, 3 := by
      apply sum_le_sum
      intro i _
      have hh := ((l i).val j.val).val_lt
      unfold digit
      omega
    _ = E.card * 3 := by simp
    _ ≤ _ := by omega

theorem no_carry (x : Word h) (t : Copies h A) (hs : E ⊆ range N) (l : ℕ → Mask)
    (j : Cell h) : (start x t + maskAdvance h l E) j < base A N :=
  Nat.add_lt_add_of_lt_of_le (start_less x t j) (maskAdvance_le h l hs j)

theorem start_bits (x : Word h) (t : Copies h A) (j : Cell h) :
    (start x t j : Bit) = x j := by
  have h₂ : (2 : Bit) = 0 := by decide
  simp [start,h₂]

theorem maskAdvance_bits (h : ℕ) (l : ℕ → Mask) (E : Block) (j : Cell h) :
    (maskAdvance h l E j : Bit) = (lab l E).val j.val := by
  have h₂ : (2 : Bit) = 0 := by decide
  simp [maskAdvance,digit,h₂,lab,Finset.sum_apply]

def entry (N : ℕ) (x : Word h × Copies h A) := pack (base A N) (start x.1 x.2)

theorem entry_injective (N : ℕ) : Function.Injective (entry (h := h) (A := A) N) := by
  rintro ⟨x,t⟩ ⟨y,u⟩ eq
  have h₁ : start x t = start y u :=
    pack_injective (B := base A N) (fun j => (start_less x t j).trans_le (Nat.le_add_right _ _))
      (fun j => (start_less y u j).trans_le (Nat.le_add_right _ _)) eq
  have ex : x = y := by
    funext j
    rw [← start_bits x t j,h₁,start_bits]
  subst y
  congr 1
  funext j
  have he := congrFun h₁ j
  unfold start at he
  exact Fin.ext (by omega)

end Witness
