module
public import Katznelson.ProbeAxis

/-! A simultaneous small-ball estimate for an array of binary perturbations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
abbrev Bits (τ : Type) (m : ℕ) := τ × Point m → Bool

theorem bits_bound (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (v z : τ → Point m → ℂ) (hv : ∀ t j, 1 ≤ ‖v t j‖)
    (A : Finset (Bits τ m))
    (ha : ∀ b ∈ A, ∀ t, ‖∑ j, (z t j + if b (t,j) then v t j else 0)‖ ≤ R) :
    A.card ^ 2 * N^Fintype.card τ ≤ (Fintype.card (Bits τ m))^2 := by
  choose d w hw using fun t => good_row _ (hv t)
  let e (t : τ) : Fin m ↪ τ × Point m :=
    ⟨fun i => (t,w t i),fun _ _ h => (w t).injective (congrArg Prod.snd h)⟩
  let cost (t : τ) (j : Point m) := (v t j * direction (d t)).re
  let g (t : τ) (b : Bits τ m) :=
    ((∑ j, z t j) * direction (d t)).re + coins (Prod.mk t) (cost t) b
  refine test_saving g e (R := R) (by simpa using hn) ?_ ?_ A ?_
  · intro t b
    have hc : Rises (fun s => coins (Prod.mk t) (cost t) (put (e t) b s)) := by
      refine coins_rise _ _ _ (fun i => ⟨w t i,rfl⟩) ?_ b
      intro j i h
      have he : j = w t i := congrArg Prod.snd h
      rw [he]
      exact hw t i
    intro S T h
    dsimp only [g]
    rw [add_assoc]
    exact add_le_add_right (hc S T h) _
  · intro t u hne b s
    unfold g
    congr 1
    apply sum_congr rfl
    intro j _
    have h : (u,j) ∉ Set.range (e t) := by
      rintro ⟨a,he⟩
      exact hne (congrArg Prod.fst he)
    rw [put_out _ _ _ _ h]
  intro b hb t
  let y := ∑ j, (z t j + if b (t,j) then v t j else 0)
  have he : g t b = (y * direction (d t)).re := by
    simp only [g,coins,cost,y,sum_add_distrib,add_mul,Complex.add_re,sum_mul,
      Complex.re_sum,ite_mul,zero_mul,apply_ite Complex.re,Complex.zero_re]
  rw [he]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,direction_norm,mul_one]
  exact ha b hb t

end Katznelson.Probes
end
