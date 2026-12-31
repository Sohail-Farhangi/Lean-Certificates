module

public import PCoeff.IslandInterval

/-! # Identification of finite past words on free sites -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

variable {v : ℕ → ℕ} {f : ℕ → β} {Z : ℤ → β} {t : ℤ}


open PMix.Tree

theorem agree {α : Type} (g : α → β) {w : ℕ → α}
    (h : ∀ j, j < m → f j = g (w j)) : word f m = (word w m).map g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [word,word,List.map_append,ih (fun j hj ↦ h j (by omega)),h m (by omega)]
    rfl

theorem pullFree {α : Type} {g : α → β} {w : ℕ → α}
    (h : LimitAt (insertAt Y Q P (g ∘ w)) v Z) (ht : freeTail Q P v t) (m : ℕ) :
    ∃ b, word (fun j ↦ Z (t-m+j)) m = (segment w b m).map g := by
  obtain ⟨n,hn,he⟩ := ((ht m).and_eventually (matched h t m)).exists
  refine ⟨window v t m n,agree g (w:= fun j ↦ w (window v t m n+j)) ?_⟩
  intro j hj
  rw [← he j hj,free_site Y _ (hn j hj)]
  rfl

end Islands

end PMix.Fixed
