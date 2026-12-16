module
public import Katznelson.SwitchDraw

/-! The only cross-channel requirements are the common scales, an upper bound on the small registers, and the chosen spectral accuracy. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {K d t N J H r m A k T : ℕ} {ε η ν : ℝ}
    {D : Reducer (Fin r) t η} {l : Probes.Axis r m → ℕ}
    (S : Scale K d t N J H r m A k T ε η ν D l)

variable {B : ℕ} {p q : Fin B → ℕ} {w : Fin B → ℕ} {β : ℝ}

structure Eligible (N J H k T : ℕ) (η ν β : ℝ) (p q : Fin B → ℕ)
    [∀ j, NeZero (q j)] : Prop where
  fresh : ∀ j, N^(20*((H+4*J)*k)) < p j ∧ p j ≤ N^(60*((H+4*J)*k))
  small : Fintype.card (Ringlets q) ≤ N
  bound : 1/(T:ℝ) ≤ β
  pi : π ≤ J
  roots : ∀ i, J^2 < q i
  pay : 2*π*ν ≤ η
  total : 2*π*(B*ν) ≤ η

variable [∀ i, NeZero (l i)] [∀ j, Fact (p j).Prime] [∀ j, NeZero (q j)]

include S in
theorem Scale.channel (E : Eligible N J H k T η ν β p q) (w : Fin B → ℕ) :
    Nonempty (Channel (Horiz l D.s d (N^5)) (Masks p q) (Fin (N^6)) w β N t ε η) := by
  have : Nonempty (Fin (N^6)) := ⟨⟨0,S.samples_pos⟩⟩
  choose a V hr hs hs' hb using fun b =>
    S.draw (E.fresh b).1 (E.fresh b).2 E.small E.bound
  have h : Ready (Horiz l D.s d (N^5)) (p:=p) (q:=q) a t ε η ν V := hr
  refine pack h hs hs' hb S.pay.le ((by positivity : (0:ℝ) ≤ 1/(J:ℝ)).trans S.phase)
    E.pay E.total (fun b => (tuning (q b) (w b) 1 : ZMod (q b))) ?_
  exact fun b => (dial (E.roots b) E.pi (w b)).trans S.phase

end Katznelson.Switches
end
