module

public import PCoeff.CoinPlus
public import PCoeff.CoinAt

/-! # A forced subword between low-growth exterior words -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Fixed.Pressure Real
open scoped Classical
variable {ι : Type*} {n m l r N j d : ℕ} {E F U : Set (List ι)} (G : Gauge ι)

variable (v : List ι)


def Forces (E : Set (List ι)) (v : List ι) :=
  ∀ x y : List ι, x ∉ E → y ∉ E → x ++ (v ++ y) ∈ E

def fresh (E : Set (List ι)) (N j : ℕ) :=
  E ∩ clean v N j ∩ occurs v (slot v N j)

theorem pushed (hv : Forces E v) (hn : slot v N (j+1) + r = n) :
    stock G (slot v N j) (clean v N j ∩ Eᶜ) *
      (stock G v.length {v} * stock G r Eᶜ) ≤ stock G n (fresh v E N j) := by
  let U := {y : List ι | ∃ z, z ∉ E ∧ y = v ++ z}
  have hs : stock G v.length {v} * stock G r Eᶜ ≤ stock G (v.length+r) U := by
    apply lower G rfl
    rintro x hx _ y hy _
    rw [show x = v from hx]
    exact ⟨y,hy,rfl⟩
  apply (mul_le_mul_of_nonneg_left hs (stock_nn _ _ _)).trans
  rw [slot_next, Nat.add_assoc] at hn
  apply lower G hn
  rintro x ⟨hx,he⟩ hl _ ⟨z,hz,rfl⟩ _
  exact ⟨⟨hv _ _ he hz,clean_past v hx hl _⟩,hit v _ _ hl⟩

theorem pay (G : Gauge ι) (n N j : ℕ) (E : Set (List ι)) :
    stock G n (fresh v E N j) + stock G n (E ∩ clean v N (j+1)) ≤
      stock G n (E ∩ clean v N j) := by
  apply add_le G
  · exact fun _ hx hy ↦ hy.2 j (Nat.lt_succ_self _) hx.2
  · exact fun _ h ↦ h.1
  · exact fun _ h ↦ ⟨h.1,fun i hi ↦ h.2 i (by omega)⟩

end Coin

end PMix.Fixed
