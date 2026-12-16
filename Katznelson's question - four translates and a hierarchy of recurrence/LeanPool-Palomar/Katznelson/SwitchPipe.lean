module
public import Katznelson.SwitchFixed

/-! A band step translates its own phase and may affect every later phase register. It changes no earlier register and has exactly the triangular spectrum needed above. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

open Channels
variable {B : ℕ} {p q : Fin B → ℕ} {U : Type}
abbrev Ringlets (p : Fin B → ℕ) := ∀ b, ZMod (p b)
abbrev Masks (p q : Fin B → ℕ) := Ringlets p × Ringlets q
abbrev Token (p q : Fin B → ℕ) (b : Fin B) := ZMod (p b) × Ringlets q
abbrev Tokens (p q : Fin B → ℕ) (U : Type) := ∀ b, U → Token p q b

def pipe (p q : Fin B → ℕ) (b : Fin B) : Token p q b →+ Masks p q where
  toFun w := (Pi.single b w.1,fun i => if b < i then w.2 i else 0)
  map_zero' := by ext <;> simp
  map_add' x y := by
    apply Prod.ext
    · funext j
      by_cases h : j = b
      · subst j; simp
      simp [Pi.single_eq_of_ne h]
    funext j
    by_cases h : b < j <;> simp [h]

def central (p : Fin B → ℕ) (k : Ringlets q) (b : Fin B) : Masks p q :=
  (0,Pi.single b (k b))

def hop (k : Ringlets q) (a : Tokens p q U) (b : Fin B) :=
  translate (central p k b) (pipe p q b) (a b)

theorem shoots (k : Ringlets q) (p : Fin B → ℕ) (i j : Fin B) (h : i < j) :
    ∃ w, pipe p q i w = central p k j := by
  refine ⟨(0,Pi.single j (k j)),?_⟩
  apply Prod.ext
  · simp [pipe,central]
  funext b
  by_cases e : b = j
  · subst b; simp [pipe,central,h]
  simp [pipe,central,Pi.single_eq_of_ne e]

theorem hop_fair [∀ b, NeZero (p b)] [∀ b, NeZero (q b)] [Fintype U] [Nonempty U]
    (k : Ringlets q) {a : Tokens p q U} {β : ℝ} (ha : ∀ i, Bias (a i) β) :
    Fair (hop k a) β :=
  translated_fair (central p k) (pipe p q) a (shoots k p) ha

end Katznelson.Switches
end
