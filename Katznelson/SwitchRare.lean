module
public import Katznelson.SwitchShare

/-! The trigger estimate in counting form, deduced from the stronger bound at every fixed high address. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] {ξ : ℝ}

theorem sections {P : X × Y → Prop} (h : ∀ x, Less ξ (fun y => P (x,y))) :
    Less ξ P := by
  classical
  intro C hc
  have ht (x : X) :
      ((C.filter (fun u => u.1 = x)).card:ℝ) < ξ*Fintype.card Y := by
    let D := univ.filter fun y => (x,y) ∈ C
    have hm : (C.filter (fun u => u.1 = x)).card ≤ D.card := by
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨a,b⟩ hab
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hab
        exact mem_filter.mpr ⟨mem_univ _,by rw [← h₂]; exact h₁⟩
      intro a ha b hb he
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
    exact (Nat.cast_le.mpr hm).trans_lt (h x D (fun _ hy => hc _ (mem_filter.mp hy).2))
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun _ _ => mem_univ _),
    Nat.cast_sum,Fintype.card_prod,Nat.cast_mul]
  apply (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ht i)).trans_le
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

namespace Kit
variable (C : Kit B w β K U δ)

theorem trigger [Nonempty I] [DecidableEq I] (hB : ∀ i, 0 < B i)
    (h : (Fintype.card (Cell B):ℝ) < ξ*C.N) :
    Less ξ (fun v : C.X × C.MasksAt => C.bad v.1 v.2 = true) := by
  apply sections
  intro x A ha
  apply C.perHigh h x A
  intro y hy
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let j : Fin (B i) := ⟨0,hB i⟩
  exact ⟨⟨i,j⟩,((light_iff _).mp (ha y hy) i j).trans (by norm_num)⟩

end Kit

end Katznelson.Switches
end
