module
public import Katznelson.SwitchValve

/-! One family of compensators controls all phase registers and all horizontal translations in the channel. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {p q : Fin B → ℕ} {U X : Type}
    {k : Ringlets q} {a : Tokens p q U} {b j : Fin B} {i : U} {v : Masks p q}

abbrev Bank (X : Type) (p : Fin B → ℕ) := ∀ b, Valve X (ZMod (p b))

variable {G : X → X → Prop} {C : Bank X p} {t : ℕ} {ε η ν : ℝ}
def Ready (G : X → X → Prop) (a : Tokens p q U) (t : ℕ) (ε η ν : ℝ) (C : Bank X p) :=
  ∀ b, Behaves G (fun i => (a b i).1) t ε η ν (C b)

def line (C : Bank X p) (h : Charges X p) (x : X) (v : Masks p q) : Line B :=
  fun b => ⟨(C b).score x (v.1 b),phase h x v b,(C b).beam x (v.1 b)⟩

structure Pays (G : X → X → Prop) (a : Tokens p q U) (C : Bank X p)
    (ν : ℝ) (h : Charges X p) : Prop where
  wide : ∀ b j x x', G x x' → ∀ y, |h b j x' y - h b j x y| ≤ ν
  move : ∀ b j x y i,
    ((C b).score x y < 3 ∨ (C b).score x (y+(a b i).1) < 3) →
    |h b j x (y+(a b i).1) - h b j x y - amount ((a b i).2 j)| ≤ ν

theorem Ready.fees [∀ j, NeZero (q j)] (hr : Ready G a t ε η ν C) :
    ∃ h, Pays G a C ν h := by
  choose h hh he using fun b j => (hr b).pay (fun i => amount ((a b i).2 j))
    (fun _ => amount_unit _)
  exact ⟨h,hh,he⟩

variable {h : Charges X p}

theorem Ready.slides (hr : Ready G a t ε η ν C) (hp : Pays G a C ν h)
    (hn : 0 ≤ ν) (hη : 2*π*(B*ν) ≤ η) {x x' : X} (he : G x x') (v : Masks p q) :
    Slide t ε η (line C h x v) (line C h x' v) :=
  ⟨fun j => (hr j).wide x x' he (v.1 j),
   fun j => (across h x x' v j hn (fun b => hp.wide b j x x' he _)).trans hη,
   fun j => (hr j).go x x' he _⟩

end Katznelson.Switches
end
