module
public import Katznelson.SwitchScale

/-! Choose one band with any fixed later phase space whose size has been budgeted. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {K d t N J H r m A k T : ℕ} {ε η ν : ℝ}
    {D : Reducer (Fin r) t η} {l : Probes.Axis r m → ℕ}
    (S : Scale K d t N J H r m A k T ε η ν D l)

variable [∀ i, NeZero (l i)] {β : ℝ}
include S

theorem Scale.draw {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G] [Fintype G]
    (hp : N^(20*((H+4*J)*k)) < p) (hp' : p ≤ N^(60*((H+4*J)*k)))
    (hg : Fintype.card G ≤ N) (hb : 1/(T:ℝ) ≤ β) :
    ∃ (a : Channels.Samples (Fin (N^6)) p G) (V : Valve (Grid l) (ZMod p)),
      Behaves (Horiz l D.s d (N^5)) (Channels.fst a) t ε η ν V ∧
      (∀ x, Saving N (fun y => V.score x y < 4)) ∧
      (∀ y, Saving N (fun x => V.score x y < 4)) ∧
      Channels.Bias a β := by
  obtain ⟨a,hf,hβ⟩ := Channels.generators S.base S.long hp hp' hg S.index S.samples
  have hy : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨u,hu,he⟩ := choose_array (s:=D.s) S.base S.grid S.cap S.pos S.count
    S.toll S.size S.walk S.lower S.upper S.pi (hp.le.trans hy.ge) (hy.le.trans hp') hf S.pay S.cost
  have hs := Probes.sparse (a:=Channels.fst a) S.base S.width S.taper hu
  exact ⟨a,valve D A J u (Channels.fst a),behaves D S.width S.taper S.phase
    S.eps.le S.tol S.horizontal he,hs.1,hs.2,fun ψ hψ => (hβ ψ hψ).trans hb⟩

end Katznelson.Switches
end
