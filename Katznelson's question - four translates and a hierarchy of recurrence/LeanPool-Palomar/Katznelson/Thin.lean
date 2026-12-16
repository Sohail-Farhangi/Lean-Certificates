module
public import Katznelson.Marks

@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p K r : ℕ} [NeZero p]

def Thin (u : Mark p K) : Prop := ∃ t, ∀ k, (t,k) ∈ u → (t+1,k) ∉ u

def Active (u : Mark p K) : Prop := ∀ t, ∃ k, (t,k) ∈ u

theorem tagged {a : ZMod p} {c : Word m p → Fin K} {l : List (Wall m p)}
    (hc : ∀ x y, arc a (3*r/p) x y → c x ≠ c y) (h : fits r l) :
    Thin (tag a c l) := by
  obtain ⟨t,ht⟩ := small_fiber h
  refine ⟨t,fun k h₁ h₂ => ?_⟩
  obtain ⟨x,hx,hk⟩ := mem_tag.mp h₁
  obtain ⟨y,hy,hy'⟩ := mem_tag.mp h₂
  exact hc _ _ (arc_fiber _ ht hx hy) (hk.trans hy'.symm)

theorem active_tag (a : ZMod p) (c : Word m p → Fin K) {l : List (Wall m p)}
    (hl : 0 < l.length) : Active (tag a c l) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hl
  exact fun _ => ⟨_,mem_tag.mpr ⟨x,hx,rfl⟩⟩

omit [NeZero p] in
theorem Active.pos {u : Mark p K} (h : Active u) : 1 ≤ u.card := by
  obtain ⟨k,hk⟩ := h 0
  exact card_pos.mpr ⟨_,hk⟩

theorem Thin.bound {u : Mark p K} (h : Thin u) : u.card ≤ K * (p-1) := by
  obtain ⟨t,ht⟩ := h
  let f (k : Fin K) := (if (t,k) ∈ u then t+1 else t,k)
  have he : ∀ k, f k ∈ uᶜ := by
    intro k
    rw [mem_compl]
    unfold f
    split
    · exact ht k (by assumption)
    assumption
  have hi : K ≤ (uᶜ).card := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_le_card_of_injOn (s:=univ) (t:=uᶜ) f (fun k _ => he k)
        (fun _ _ _ _ eq => congrArg Prod.snd eq))
  have heq := card_add_card_compl u
  rw [Fintype.card_prod,ZMod.card,Fintype.card_fin] at heq
  rw [Nat.mul_sub,Nat.mul_one,mul_comm K p]
  omega

end Katznelson.Hamming
end
