module
public import Katznelson.ProbePatterns

/-! Testing just one family of translates suffices for a pointwise-in-x bound, by double counting. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N r M : ℕ} {q : Axis r m → ℕ}
    {Y : Type} [Fintype Y] [DecidableEq Y]

variable {k T : ℕ} [AddCommGroup Y]
abbrev Sample (q : Axis r m → ℕ) (Y : Type) (k T : ℕ) :=
  Grid q × Y × (Fin k → Fin T)

def sample (q : Axis r m → ℕ) (k : ℕ) (e : Fin T ↪ Y)
    (a : Sample q Y k T) : Trial q Y k :=
  ⟨fun _ => a.1,fun i => a.2.1 + e (a.2.2 i)⟩

theorem few (e : Fin T ↪ Y) {u : Y → Grid q} (h : ¬Bad R (sample q k e) u)
    (x : Grid q) (A : Finset Y) (ha : ∀ y ∈ A, Low R (x + u y)) :
    A.card * T ≤ Fintype.card Y * k := by
  classical
  let D (y : Y) := univ.filter fun i => y + e i ∈ A
  have hD (y : Y) : (D y).card ≤ k := by
    by_contra! hbig
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card (D y) by
        rw [Fintype.card_fin,Fintype.card_coe]; omega)
    apply h
    refine ⟨(x,y,fun i => (g i).val),?_,fun i => ha _ (mem_filter.mp (g i).property).2⟩
    exact fun _ _ he => g.injective (Subtype.ext (e.injective (add_left_cancel he)))
  have hs := sum_le_sum (s:=univ) (fun y _ => hD y)
  have he (i : Fin T) : ∑ y : Y, (if y + e i ∈ A then 1 else 0 : ℕ) = A.card := by
    have hx := Equiv.sum_comp (Equiv.addRight (e i)) (fun y : Y => if y ∈ A then (1:ℕ) else 0)
    exact hx.trans (by rw [← card_filter]; simp)
  simp only [D,card_filter] at hs
  rw [sum_comm] at hs
  simpa [he,mul_comm T] using hs

end Katznelson.Probes
end
