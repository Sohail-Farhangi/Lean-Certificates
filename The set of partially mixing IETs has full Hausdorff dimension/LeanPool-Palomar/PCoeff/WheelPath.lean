module

public import PCoeff.WheelAbove
public import PCoeff.WheelBelow

/-! # Preservation of the score through a protected block -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Wheel
variable {P Q J : List (Fin k)}

def Safe (p : Rows (Fin k)) (x z : Fin k → ℝ) (i w : Fin k) (d : ℝ) :=
  Wards p x i w d ∨ d ≤ x i ∧ d ≤ x w ∧ Orbit p z i w

theorem Safe.back (H : Safe q Y z i w d) (h : Step p e q) (hp : p.Valid)
    (hs : WidthStep e x Y) (hz : e.matrix ℝ *ᵥ z ∈ cone p) :
    Safe p x (e.matrix ℝ *ᵥ z) i w d ∧ (faced e i w → d ≤ Y e.winner) := by
  rcases H with H|⟨hi,hw,L⟩
  · exact ⟨Or.inl (H.back h hp hs).1,(H.back h hp hs).2⟩
  have hi' := hi.trans (width_le hs _)
  have hw' := hw.trans (width_le hs _)
  cases he : e.side
  · rcases above L h hp hz hs hw hi he with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨Or.inr ⟨hi',hw',hb⟩,fun _ ↦ ha.symm ▸ hw⟩
    exact ⟨Or.inl hb,fun hh ↦ (ha hh).elim⟩
  obtain ⟨ha,hb⟩ := below L h hp hz he
  exact ⟨Or.inr ⟨hi',hw',hb⟩,fun _ ↦ ha.symm ▸ hi⟩

theorem no_charge (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hj : q.jump X w = -d) (hd : 0 < d) (hl : 2*d < X w)
    (hz : product ℝ l *ᵥ z ∈ cone p) (hu : Safe q X z i w d)
    (ht : Paired (good q X (Pi.single w 1) (-d)) q X i w d) :
    Safe p x (product ℝ l *ᵥ z) i w d ∧ Paired (good p x (pole l w) (-d)) p x i w d ∧
      value p x (product ℝ l *ᵥ z) (pole l w) (-d) = value q X z (Pi.single w 1) (-d) := by
  induction h generalizing x with
  | nil =>
    rw [hw.2]
    simp only [pole,show product ℝ ([] : List (Arrow (Fin k))) = 1 from rfl,one_mulVec]
    exact ⟨hu,ht,trivial⟩
  | @cons p r q e l he h ih =>
    obtain ⟨Y,hs,hw⟩ := hw
    have hr := he.valid hp
    have hf' : Start r := hf.after (.cons he (.nil _))
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hz ⊢
    obtain ⟨ha,hb,hc⟩ := ih hr hf' hw hj (cone_step (signed he hp _) hz) hu ht
    obtain ⟨hs',hv⟩ := ha.back he hp hs hz
    refine ⟨hs',hb.transport (copies he h hp hf hs hw hj hd hl) he hp hs (meas_good ..)
      (fun _ hh ↦ cross_cut he hp hs w l (-d) _ hh) hv,?_⟩
    have ht' := correct he h hp hf hs hw hj hd hl hz
    have hg := hb.vanish hw.positive hv
    unfold wave at hg
    rwa [cutPrice,hg,mul_zero,add_zero,hc] at ht'


end Wheel

end Strand

end Hinge

end Prism
end PMix.Fixed
