module
public import Katznelson.SwitchFresh

/-! Simultaneous installation in one finite rank, with no reference to any later chromatic target. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

open Dials

theorem install [Nonempty I] (hK : 2 ≤ K) (hb : ∀ i, 0 < B i)
    (hβ : ∀ i, 0 < β i) (hδ : 0 < δ) :
    Nonempty (Kit B w β K U δ) := by
  obtain ⟨S⟩ := setup B β K U δ hb hβ hδ
  obtain ⟨N,m,A,k,l,hN,hi,hp,L⟩ := wide_grid S.D hK le_rfl S.count
    (by have := S.hJ; omega) S.hH S.hT S.toll S.cost S.step S.pos S.tol S.floor
  let : ∀ i, NeZero (l i) := fun i => ⟨(hp i).ne_zero⟩
  let : Nonempty (Fin (N^6)) := ⟨⟨0,L.samples_pos⟩⟩
  obtain ⟨p,sep,he⟩ := S.supply L hN hi hp
  let : ∀ j, Fact (p j).Prime := fun j => ⟨sep.big.prime _⟩
  have ht := sep.all
  refine ⟨{ X := Grid l, Y := SetOfMasks p S.q, T := Fin (N^6)
            cycle := ht.1, fresh := ht.2, mask := sep.mask, coprime := sep.different
            G := Horiz l S.D.s (3*K) (N^5), graph := L.high, loopless := L.no_loops
            cayley := ?_, N := N, lower := S.small.trans (S.smaller hN)
            E := S.E, ε := S.ε, η := S.η, pos := S.pos, le := S.le, half := S.half
            gain := S.gain, paid := S.paid, precision := S.precision
            data := fun i => Classical.choice (L.channel (he i) (w i)) }⟩
  intro x y z h
  unfold Horiz
  rwa [add_sub_add_left_eq_sub]

end Katznelson.Switches
end
