module

public import PMix.ZipChange

/-! # Iteration of the chart transport along a labelled walk -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors Set
open scoped Matrix

variable {α X : Type*} [DecidableEq α] {H : Motion X} {P : ℝ → ℝ → X} {d : ℝ}
    {p q : Rows α} {x y a b : α → ℝ} {e : Arrow α}


variable [Fintype α]
variable {l : List (Arrow α)}

theorem Chart.walk (C : Chart H P d p x a) (ht : Walk p l q)
    (hp : p.Valid) (hx : Widths l x y) (hd : ∀ i, d ≤ y i) :
    ∃ b, Chart H P d q y b ∧ roof q b = roof p a ᵥ* product ℝ l := by
  induction ht generalizing x a with
  | nil =>
    rw [hx.2] at C
    exact ⟨a,C,by simp [product]⟩
  | @cons p q r e l hs _ ih =>
    obtain ⟨z,hz,hf⟩ := hx
    obtain ⟨c,hc⟩ := signed_next e a
    obtain ⟨b,hb,he⟩ := ih (C.step hs hp hz hc ((hd _).trans (width_mono hf _)))
      (hs.valid hp) hf
    refine ⟨b,hb,?_⟩
    rw [he,change_roof hs hp hc,Matrix.vecMul_vecMul]
    rfl

end PMix.Zip
