module
public import Katznelson.CornersApart

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M N J U P R B : ℕ} [NeZero M] {s : Rates n}

def Quiet (s : Rates n) (R : ℕ) (b : Tape n M N J U) (z : Paint n M P) :=
  ∀ u : Fin J × Fin P, ‖probe z id (coeff s b u)‖ ≤ R

def Screen (s : Rates n) (N J U R : ℕ) (z : Paint n M P) :=
  ∀ b : Tape n M N J U, Suitable s b → ¬ Quiet s R b z

theorem screen_exists (s : Rates n) (hm : J*(2*(U+1)+1)+2*(U+1) < M^2)
    (hn : 2*N ≤ M) (hs : (4*R+1)^2*B ≤ N/2+1)
    (hc : Fintype.card (Tape n M N J U) ^ 2 < B^(J*P)) :
    ∃ z : Paint n M P, Screen s N J U R z := by
  let A (b : Tape n M N J U) := (univ : Finset (Paint n M P)).filter
    fun z => Suitable s b ∧ Quiet s R b z
  have he (b : Tape n M N J U) :
      (A b).card ^ 2 * B^(J*P) ≤ (Fintype.card (Paint n M P))^2 := by
    by_cases hb : Suitable s b
    case neg => simp [A,hb]
    let L := free b.2.1
    have hd : (4*R+1)^2*B ≤ Fintype.card L/2+1 := by
      rw [Fintype.card_coe]
      unfold L
      have := untouched b.2.1
      omega
    choose a ha using fun t (l : L) =>
      dominant (p := M^2) (idx b t) (sample s b t l)
    let E (u : Fin J × Fin P) : L ↪ Key n M P :=
      ⟨fun l => (idx b u.1,l,a u.1 l,u.2),
        fun _ _ h => Subtype.ext (congrArg (fun k => k.2.1) h)⟩
    have hp (u : Fin J × Fin P) (l : L) : 1 ≤ ‖coeff s b u (E u l)‖ := by
      change 1 ≤ ‖coeff s b u (idx b u.1,l,a u.1 l,u.2)‖
      rw [coeff,ite_eq_left rfl,ite_eq_left rfl,norm_mul,phase_unit,mul_one,
        norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (weight_pos ..)]
      simpa using ha u.1 l
    have hh (u v : Fin J × Fin P) (hne : u ≠ v) (l : L) : coeff s b v (E u l) = 0 := by
      by_contra hv
      exact hne (separated hb hm l.property (a := a u.1 l)
        (fun h => by have hh := ha u.1 l; norm_num [h] at hh) hv)
    have hw := saving (coeff s b) E hd hp hh (A b) (fun _ ht => (mem_filter.mp ht).2.2)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hw
    convert hw using 2
    exact congrArg (fun v : Fintype (Paint n M P) => @Fintype.card (Paint n M P) v)
      (Subsingleton.elim _ _)
  obtain ⟨z,hz⟩ := avoid_all A hc he
  exact ⟨z,fun b hb ht => hz b (mem_filter.mpr ⟨mem_univ _,hb,ht⟩)⟩

end Katznelson.FiniteRotation.Table
end
