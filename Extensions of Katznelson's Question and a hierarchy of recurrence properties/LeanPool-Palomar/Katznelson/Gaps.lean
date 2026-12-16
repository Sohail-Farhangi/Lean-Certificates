module
public import Katznelson.Intervals
public import Katznelson.Binary

/-! A syndetic binary word gives positive upper Banach density. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Finset

def GapFour (A : Set ℤ) : Prop := ∀ j : ℤ, ∃ u : Fin 4, j+u.val ∈ A

theorem GapFour.positive {A : Set ℤ} (h : GapFour A) : Positive A := by
  classical
  choose u hu using h
  refine ⟨1/8,by norm_num,fun N => ⟨N+5,by omega,0,?_⟩⟩
  let f : ℕ → ℕ × Fin 4 := fun i => (i+(u i).val, u i)
  have hf : Function.Injective f := by
    intro i j he
    have he₁ : i + (u i).val = j + (u j).val := congrArg Prod.fst he
    have he₂ : u i = u j := congrArg Prod.snd he
    rw [he₂] at he₁
    omega
  have ht : (range (N+3)).card ≤ ((offsets A 0 (N+5)) ×ˢ (univ : Finset (Fin 4))).card := by
    refine card_le_card_of_injOn f ?_ hf.injOn
    intro i hi
    have hlt := mem_range.mp hi
    apply mem_product.mpr
    refine ⟨mem_offsets.mpr ⟨?_,?_⟩,mem_univ _⟩
    · change i+(u i).val < _
      omega
    · change 0+((i+(u i).val : ℕ):ℤ) ∈ A
      simpa using hu i
  rw [card_range,card_product,card_univ,Fintype.card_fin] at ht
  have hu' : (N:ℝ)+3 ≤ ((offsets A 0 (N+5)).card:ℝ) * 4 := by exact_mod_cast ht
  push_cast
  linarith

def Ones (y : Bits) := {j | y j = true}

def UniformWord (y : Bits) : Prop :=
  ∀ F : Finset ℤ, Syndetic {t | ∀ k ∈ F, y (k+t) = y k}

namespace Binary
variable (Y : Binary) (y : Y.states)

theorem one_iff (n : ℤ) : Y.act n y ∈ Y.one ↔ y.val n = true := by
  change y.val (0+n) = true ↔ _
  rw [zero_add]

theorem uniform_word : UniformWord y.val := by
  intro F
  let U : Set Y.states := {x | ∀ k ∈ F, x.val k = y.val k}
  have ho : IsOpen U := by
    change IsOpen {x : Y.states | ∀ k ∈ F, x.val k = y.val k}
    simp only [Set.ofPred_forall]
    apply isOpen_biInter_finset
    intro k _
    have h : Continuous (fun x : Y.states => x.val k) :=
      (continuous_apply k).comp continuous_subtype_val
    exact IsOpen.preimage h (isOpen_discrete {y.val k})
  obtain ⟨G,hG⟩ := Y.act.finite_cover Y.minimal ho ⟨y,fun _ _ => rfl⟩
  refine ⟨G,fun t => ?_⟩
  obtain ⟨j,hj,hu⟩ := hG (Y.act t y)
  rw [← Y.act.add,add_comm] at hu
  exact ⟨j,hj,hu⟩

theorem gap (h : Y.Four) : GapFour (Ones y.val) := by
  intro j
  obtain ⟨u,hu⟩ := h (Y.act j y)
  rw [← Y.act.add,add_comm,one_iff] at hu
  exact ⟨u,hu⟩

theorem avoid_diff {R : Set ℕ} (h : Y.Avoids R) {r : ℕ} (hr : r ∈ R) (hp : 0 < r) :
    (r:ℤ) ∉ Diff (Ones y.val) := by
  rintro ⟨j,hj,he⟩
  apply h.2
  refine ⟨r,hr,hp,Y.act j y,(Y.one_iff y j).mpr hj,?_⟩
  rw [← Y.act.add,add_comm,one_iff]
  exact he

end Binary
end Katznelson
end
