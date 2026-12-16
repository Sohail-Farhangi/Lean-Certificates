module
public import Katznelson.Slot

@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p K : ℕ} [NeZero p]
abbrev Mark (p K : ℕ) := Finset (ZMod p × Fin K)

open Classical in
def tag (a : ZMod p) (c : Word m p → Fin K) (l : List (Wall m p)) : Mark p K :=
  univ.filter fun z => ∃ x ∈ l, c (word a x z.1) = z.2

def move (g : ZMod p) (u : Mark p K) : Mark p K :=
  univ.filter fun z => (z.1+g,z.2) ∈ u

@[simp] theorem mem_move {u : Mark p K} {g t : ZMod p} {k : Fin K} :
    (t,k) ∈ move g u ↔ (t+g,k) ∈ u := by simp [move]

@[simp] theorem mem_tag {l : List (Wall m p)} {a t : ZMod p}
    {c : Word m p → Fin K} {k : Fin K} :
    (t,k) ∈ tag a c l ↔ ∃ x ∈ l, c (word a x t) = k := by simp [tag]

@[simp] theorem move_zero (u : Mark p K) : move 0 u = u := by
  ext ⟨t,k⟩
  simp

theorem move_add (g h : ZMod p) (u : Mark p K) :
    move g (move h u) = move (g+h) u := by
  ext ⟨t,k⟩
  simp [add_assoc]

theorem move_card (g : ZMod p) (u : Mark p K) : (move g u).card = u.card := by
  apply card_bij (fun z _ => (z.1+g,z.2))
  · rintro ⟨t,k⟩ h
    exact mem_move.mp h
  · rintro ⟨t,k⟩ _ ⟨s,b⟩ _ h
    simpa using h
  rintro ⟨t,k⟩ h
  exact ⟨(t-g,k),by simpa using h,by simp⟩

theorem tag_sh (a : ZMod p) (c : Word m p → Fin K) (l : List (Wall m p)) (g : ZMod p) :
    tag a c ((rotors m p).sh g l) = move g (tag a c l) := by
  ext ⟨t,k⟩
  simp only [mem_tag,mem_move,Cyclic.sh,rotors]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨y,hy,by rwa [word_rotate] at he⟩
  rintro ⟨x,hx,he⟩
  exact ⟨_,List.mem_map_of_mem hx,by rwa [word_rotate]⟩

theorem tag_mono (a : ZMod p) (c : Word m p → Fin K) {u l : List (Wall m p)}
    (h : List.Sublist u l) : tag a c u ⊆ tag a c l := by
  rintro ⟨t,k⟩ ht
  obtain ⟨x,hx,hc⟩ := mem_tag.mp ht
  exact mem_tag.mpr ⟨x,h.subset hx,hc⟩

end Katznelson.Hamming
end
