module
public import Revision.ZAOblique
public import Revision.ZAArithmetic
public import Revision.ZHolds
public import Revision.ZAErg

/-! A finite orbit modulo the previous stabilizer gives a nonzero space at the next grade. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
variable {F} {g : Sym R} {c : ℤ}
theorem pass (U : Tile Y (F.group i p))
    (hy : ∀ a ∈ F.group (i+1) p, Respect Y a) (hp : PureBase Y (F.group (i+1) p))
    (hd : U.Dark) (hc : c ≠ 0) (h : F.Charge i p c g)
    (hx : ∀ x, g x ∈ U.space ↔ x ∈ U.space) : U.space = ⊥ := by
  let G : Reps c → Sym R := fun n => F.rep i n.val
  have := reps_finite c
  let := Fintype.ofFinite (Reps c)
  have := reps_ne hc
  have hs : Stable Y (F.group i p) := by
    rintro a ⟨u,t,hu,rfl⟩
    exact (hy _ ⟨u,t,hu.trans (Nat.le_succ _),rfl⟩).eqv
  have hG (j : Reps c) : F.Charge i p j.val (G j) := F.rep_charge _ _ _
  refine U.finite_pass (F.ergodic i p) hs hd (fun _ ha => F.inverse ha) hy hp G
    (fun j => hy _ (hG j).high) (fun j => F.normal (hG j).high) ?_
  intro a ha n
  obtain ⟨d,hd⟩ := Charge.src ha
  obtain ⟨j,l,he⟩ := reps hc (d+n.val)
  let b := (G j)⁻¹ * (a * G n) * (g^l)⁻¹
  have hb : F.Charge i p 0 b := by
    have ht := ((hG j).inv.mul (hd.mul (hG n))).mul (h.power l).inv
    rwa [show -j.val + (d+n.val) + -(c*l) = 0 by omega] at ht
  refine ⟨j,fun x hxx => ⟨_,U.move hb.low _ (U.holds_zpow hx l hxx),?_⟩⟩
  change (a * G n) x = (G j * (b * g^l)) x
  rw [show b * g^l = (G j)⁻¹ * (a * G n) by unfold b; rw [inv_mul_cancel_right],
    mul_inv_cancel_left]
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
