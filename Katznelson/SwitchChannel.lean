module
public import Katznelson.SwitchCount

/-! An assembled channel: spectral, pointwise, and dynamical conclusions for the same data. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {X Y U : Type} {B N t : ℕ}
    {G : X → X → Prop} {β ε η ν : ℝ}
    {p q : Fin B → ℕ} {w : Fin B → ℕ}

structure Channel (G : X → X → Prop) (Y U : Type) [AddCommGroup Y] [Fintype Y]
    [Fintype X] [Fintype U] (w : Fin B → ℕ) (β : ℝ) (N t : ℕ) (ε η : ℝ) where
  step : Fin B → U → Y
  line : X → Y → Line B
  range : ∀ x y b, scores (line x y) b ∈ Set.Icc (0:ℝ) 6
  fair : Channels.Fair step β
  sparse : ∀ j x, Saving N (fun y => scores (line x y) j < 4)
  sparse' : ∀ j y, Saving N (fun x => scores (line x y) j < 4)
  slide : ∀ x x', G x x' → ∀ y, Slide t ε η (line x y) (line x' y)
  push : ∀ x y b i, Push b (w b) η (line x y) (line x (y+step b i))

variable [Fintype X] [Fintype U] [Nonempty U]
    [∀ j, NeZero (p j)] [∀ j, NeZero (q j)]

theorem pack {C : Bank X p} {a : Tokens p q U}
    (hr : Ready G a t ε η ν C)
    (hs : ∀ b x, Saving N (fun y => (C b).score x y < 4))
    (hs' : ∀ b y, Saving N (fun x => (C b).score x y < 4))
    (hb : ∀ i, Channels.Bias (a i) β)
    (hn : 0 ≤ ν) (he : 0 ≤ η) (hν : 2*π*ν ≤ η) (hB : 2*π*(B*ν) ≤ η)
    (k : Ringlets q) (hk : ∀ b, dist (rot (turn (k b))) (twist (w b) 1) ≤ η) :
    Nonempty (Channel G (Masks p q) U w β N t ε η) := by
  obtain ⟨h,hh⟩ := hr.fees
  exact ⟨⟨hop k a,line C h,fun x y b => (hr b).range x (y.1 b),hop_fair k hb,
    fun b x => (hs b x).project.fst,fun b y => hs' b (y.1 b),
    fun _ _ hg => hr.slides hh hn hB hg,hr.push hh he hν hk⟩⟩

end Katznelson.Switches
end
