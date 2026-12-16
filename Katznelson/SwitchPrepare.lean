module
public import Katznelson.SwitchSetup

/-! The scales through the choice of horizontal tolerance and the small phase primes, for arbitrary band counts and tolerances. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

theorem setup [Nonempty I] (B : I → ℕ) (β : I → ℝ) (K U : ℕ) (δ : ℝ)
    (hb : ∀ i, 0 < B i) (hβ : ∀ i, 0 < β i) (hδ : 0 < δ) :
    Nonempty (Setup B β K U δ) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have : Nonempty (Cell B) := ⟨⟨i,⟨0,hb i⟩⟩⟩
  obtain ⟨E⟩ := blender (Cell B) (by decide : 2 ≤ 2) (half_pos hδ)
  obtain ⟨η,hη,ht,hp⟩ := set_phase hδ E.pos
  obtain ⟨ν,hν,hr,hc⟩ := allot B hη
  obtain ⟨T,hT,hs⟩ := accuracy β hβ
  obtain ⟨J,hj,hJ,hpi,he⟩ := denominator (U + Fintype.card (Cell B)) hη
  obtain ⟨H,hH,hf⟩ := factor hν (2*((4*J:ℕ):ℝ)+2)
  let r := rows (3*K) (4*J) H
  have hr' : 0 < r := by unfold r rows; positivity
  have : Nonempty (Fin r) := ⟨⟨0,hr'⟩⟩
  obtain ⟨D⟩ := reducer (Fin r) E.order hη
  obtain ⟨ε,hε,hl,hu,hg,hx⟩ := set_horizontal E.pos hη D.pos
  have hs' := Channels.base_power hJ 2 (by decide)
  obtain ⟨q,hi,hq⟩ := fresh_primes hJ (show Fintype.card (Cell B) ≤ J^2 by omega)
  exact ⟨⟨E,η,ε,ν,J,H,r,T,D,q,hε,hl,hu,hg,ht,hp,hν,hT,hJ,hH,by omega,by omega,
    hs,rfl,hf,hc,hr,hpi,he,hx,⟨fun b => (hq b).1,hi,
      fun b => lt_trans (by omega) (hq b).2.1⟩,fun b => (hq b).2⟩⟩

end Katznelson.Switches
end
