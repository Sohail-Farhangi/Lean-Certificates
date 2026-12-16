module
public import Katznelson.Rows
public import Katznelson.Drift

/-! Encode a labeled walk using a starting vertex and one letter
per step. A reset may replace a whole row at once. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N : ℕ} (H : Rows n M s)

abbrev Letter := (Bool × Fin n) ⊕ (Σ l, H.D l)

def motion : H.Letter → H.V
  | .inl (true,i) => H.push i
  | .inl (false,i) => -H.push i
  | .inr ⟨l,u⟩ => Pi.single l u

def change (j : Fin n) : H.Letter → ℤ
  | .inl (true,i) => lead (some i) j
  | .inl (false,i) => -lead (some i) j
  | .inr _ => 0

def mark : H.Letter → Finset (Fin M)
  | .inl _ => ∅
  | .inr ⟨l,_⟩ => {l}

theorem change_one (j : Fin n) (a : H.Letter) : |H.change j a| ≤ 1 := by
  rcases a with ⟨b,i⟩|u
  · cases b <;> simpa [change] using lead_bound (some i) j
  simp [change]

theorem motion_addr (l : Fin M) (j : Fin n) (a : H.Letter) (h : l ∉ H.mark a) :
    H.addr l j (H.motion a l) = (H.change j a:ℤ) := by
  rcases a with ⟨b,i⟩|⟨r,u⟩
  · cases b <;> simp [change,motion,H.increment]
  have hr : l ≠ r := by simpa [mark] using h
  simp [motion,change,Pi.single_eq_of_ne hr]

def free (a : Fin N → H.Letter) := univ \ univ.biUnion (fun i => H.mark (a i))

theorem free_card (a : Fin N → H.Letter) : M ≤ (H.free a).card + N := by
  let A := univ.biUnion fun i => H.mark (a i)
  have h : A.card ≤ N := by
    have hh (i : Fin N) : (H.mark (a i)).card ≤ 1 := by
      rcases he : a i with ⟨b,j⟩|⟨l,u⟩ <;> simp [mark]
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := univ) (fun i _ => hh i)
  have he : (H.free a).card + A.card = M := by
    rw [free,card_sdiff_add_card_eq_card (subset_univ A),card_univ,Fintype.card_fin]
  omega

def location (x : H.V) (a : Fin N → H.Letter) : ℕ → H.V
  | 0 => x
  | t+1 => if ht : t < N then location x a t + H.motion (a ⟨t,ht⟩) else x

end Katznelson.FiniteRotation.Rows
end
