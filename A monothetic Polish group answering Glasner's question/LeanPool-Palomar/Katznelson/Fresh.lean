module
public import Katznelson.Ink
public import Katznelson.Coins

/-! Simultaneous probes need no independence assumptions on the
touched rows. Only selected keys are required to be fresh. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Classical

variable {Λ τ ρ : Type} [Fintype ρ] (key : τ → ρ → Λ) (c : τ → ρ → ℂ)
    (D : Finset ρ)

def Fresh : Prop :=
  ∀ t u i j, i ∈ D → key t i = key u j → t = u ∧ i = j

theorem probe_saving [Fintype τ] [Fintype Λ] {N R : ℕ}
    (hn : (4*R+1)^2 * N ≤ D.card / 2 + 1)
    (hfr : Fresh key D) (hc : ∀ t i, ‖c t i‖ = 1)
    (A : Finset (Ink Λ))
    (ha : ∀ z ∈ A, ∀ t, ‖probe z (key t) (c t)‖ ≤ R) :
    A.card ^ 2 * N^Fintype.card τ ≤ (Fintype.card (Ink Λ))^2 := by
  choose b hb using fun t i => favorable _ (hc t i)
  let e (t : τ) : D ↪ Λ × Dir :=
    ⟨fun i => (key t i.val,b t i.val),fun i j h =>
      Subtype.ext (hfr t t i j i.property (congrArg Prod.fst h)).2⟩
  let g (t : τ) (z : Ink Λ) := (probe z (key t) (c t)).re
  refine test_saving g e (R := R) (by simpa using hn) ?_ ?_ A
    (fun z hz t => (Complex.abs_re_le_norm _).trans (ha z hz t))
  · intro t z
    let κ (u : ρ × Dir) := (key t u.1,u.2)
    let w (u : ρ × Dir) := (c t u.1 * direction u.2).re
    have h (s : Finset D) : g t (put (e t) z s) = coins κ w (put (e t) z s) :=
      probe_re _ _ _
    simp_rw [h]
    refine coins_rise _ _ _ (fun i => ⟨(i.val,b t i.val),rfl⟩) ?_ _
    intro u i hi
    have h₁ : key t i.val = key t u.1 := congrArg Prod.fst hi.symm
    have h₂ : u.2 = b t i.val := congrArg Prod.snd hi
    have he := (hfr _ _ _ _ i.property h₁).2
    unfold w
    rw [h₂,← he]
    exact hb _ _
  intro t u hne z s
  unfold g
  rw [probe_re,probe_re]
  apply sum_congr rfl
  intro i _
  have h : (key u i.1,i.2) ∉ Set.range (e t) := by
    rintro ⟨a,ha'⟩
    exact hne (hfr _ _ _ _ a.property (congrArg Prod.fst ha')).1
  rw [put_out _ _ _ _ h]

end Katznelson.FiniteRotation
end
