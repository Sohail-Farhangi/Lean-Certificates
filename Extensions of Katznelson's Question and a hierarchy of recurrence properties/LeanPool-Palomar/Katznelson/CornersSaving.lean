module
public import Katznelson.Fresh

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

theorem favorableLarge (z : ℂ) (h : 1 ≤ ‖z‖) :
    ∃ b : Dir, 1/2 ≤ (z * direction b).re := by
  by_contra! hn
  have hr : 1 ≤ ‖z‖^2 := one_le_pow₀ h
  rw [Complex.sq_norm,Complex.normSq_apply] at hr
  have h₁ := hn (true,true)
  have h₂ := hn (true,false)
  have h₃ := hn (false,true)
  have h₄ := hn (false,false)
  simp [direction] at h₁ h₂ h₃ h₄
  nlinarith

theorem saving {τ ι Λ : Type} [Fintype τ] [Fintype ι] [Fintype Λ]
    (c : τ → Λ → ℂ) (a : τ → ι ↪ Λ) {R B : ℕ}
    (hn : (4*R+1)^2 * B ≤ Fintype.card ι / 2 + 1)
    (hc : ∀ t i, 1 ≤ ‖c t (a t i)‖)
    (hoff : ∀ t u, t ≠ u → ∀ i, c u (a t i) = 0)
    (A : Finset (Ink Λ))
    (ha : ∀ z ∈ A, ∀ t, ‖probe z id (c t)‖ ≤ R) :
    A.card ^ 2 * B^Fintype.card τ ≤ (Fintype.card (Ink Λ))^2 := by
  choose b hb using fun t i => favorableLarge _ (hc t i)
  let e (t : τ) : ι ↪ Λ × Dir :=
    ⟨fun i => (a t i,b t i),fun _ _ h => (a t).injective (congrArg Prod.fst h)⟩
  let g (t : τ) (z : Ink Λ) := (probe z id (c t)).re
  refine test_saving g e (R := R) hn ?_ ?_ A
    (fun z hz t => (Complex.abs_re_le_norm _).trans (ha z hz t))
  · intro t z
    let w (u : Λ × Dir) := (c t u.1 * direction u.2).re
    have h (s : Finset ι) : g t (put (e t) z s) = coins id w (put (e t) z s) :=
      probe_re _ _ _
    simp_rw [h]
    refine coins_rise _ _ _ (fun i => ⟨e t i,rfl⟩) ?_ _
    intro u i hi
    change u = e t i at hi
    subst u
    exact hb _ _
  intro t u hne z s
  unfold g
  rw [probe_re,probe_re]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ Set.range (e t)
  · obtain ⟨l,rfl⟩ := hi
    simp [show c u (e t l).1 = 0 from hoff t u hne l]
  exact congrArg (fun b : Bool => if b then (c u i.1 * direction i.2).re else 0)
    (put_out _ _ _ _ hi)

end Katznelson.FiniteRotation.Table
end
