module
public import Katznelson.SwitchInstall

/-! Two strict conditional rarity bounds on the full product, including the union over all channels and bands. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {X : Type} [Fintype X] {N : ℕ} {ξ : ℝ}

def Less (ξ : ℝ) (P : X → Prop) :=
  ∀ C : Finset X, (∀ x ∈ C, P x) → (C.card:ℝ) < ξ*Fintype.card X

theorem aggregate [Nonempty X] {J : Type} [Fintype J] {P : J → X → Prop}
    (h : ∀ j, Saving N (P j)) (_hn : 0 < N)
    (hx : (Fintype.card J:ℝ) < ξ*N) :
    Less ξ (fun x => ∃ j, P j x) := by
  classical
  intro C hc
  let D (j : J) := univ.filter (P j)
  have hs : C.card*N ≤ Fintype.card J * Fintype.card X := by
    apply Channels.covering _ D
    · intro x hh
      obtain ⟨j,hj⟩ := hc x hh
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact fun j => h j _ (fun _ hy => (mem_filter.mp hy).2)
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
  have he := mul_lt_mul_of_pos_right hx (by positivity : (0:ℝ) < Fintype.card X)
  rw [mul_right_comm ξ] at he
  exact lt_of_le_of_lt (by exact_mod_cast hs) he

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

namespace Kit
variable (C : Kit B w β K U δ)

def rare (x : C.X) (y : C.MasksAt) :=
  ∃ c : Cell B, scores (C.board x y c.1) c.2 < 4

theorem perMask (h : (Fintype.card (Cell B):ℝ) < ξ*C.N) (y : C.MasksAt) :
    Less ξ (fun x => C.rare x y) :=
  aggregate (P:=fun (c : Cell B) x => scores (C.board x y c.1) c.2 < 4)
    (fun c => (C.data c.1).sparse' _ (y c.1)) (Nat.zero_lt_of_lt C.lower) h

theorem perHigh [DecidableEq I] (h : (Fintype.card (Cell B):ℝ) < ξ*C.N) (x : C.X) :
    Less ξ (fun y => C.rare x y) := by
  classical
  apply aggregate (P:=fun (c : Cell B) y => scores (C.board x y c.1) c.2 < 4)
    _ (Nat.zero_lt_of_lt C.lower) h
  exact fun c => ((C.data c.1).sparse c.2 x).pull
    (fun y : C.MasksAt => y c.1) (fun v => Pi.single c.1 v) (fun _ _ => by simp)

end Kit

end Katznelson.Switches
end
