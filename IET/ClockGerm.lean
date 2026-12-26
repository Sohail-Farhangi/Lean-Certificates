module

public import IET.ClockTensor

/-!
# Pulling germs and rational functions back to the source

The equality of good filters is essential: testing an equality on the pulled
set must detect it on the entire good set at the target, not just a subset.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open Filter IET.QuotientLine

variable {A B Ω Ψ : Type*} [CommRing A] [CommRing B]

structure Change (s : Law A Ω) (t : Law B Ψ) (e : B ≃+* A) where
  U : Ω → Ψ
  good : Filter.map U s.good = t.good
  ev : ∀ x b, s.ev x (e b) = t.ev (U x) b

namespace Change

variable {s : Law A Ω} {t : Law B Ψ} {e : B ≃+* A} (Q : Change s t e)

theorem tendsto : Tendsto Q.U s.good t.good := Q.good.le

def germs : t.Values →+* s.Values where
  toFun f := f.compTendsto Q.U Q.tendsto
  map_zero' := rfl
  map_one' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl

theorem injective : Function.Injective Q.germs := by
  intro f g
  induction f,g using Germ.inductionOn₂ with
  | _ f g =>
    intro h
    apply Germ.coe_eq.mpr
    rw [← Q.good]
    change (f ∘ Q.U) =ᶠ[s.good] (g ∘ Q.U)
    exact Germ.coe_eq.mp (show ((f ∘ Q.U : Ω → ℂ) : s.Values) = g ∘ Q.U from h)

variable [IsDomain A] [IsDomain B]

abbrev scalars (e : B ≃+* A) : FractionRing B ≃+* FractionRing A :=
  IsFractionRing.ringEquivOfRingEquiv e

omit [IsDomain A] [IsDomain B] in
theorem polynomial (b : B) : Q.germs (t.polynomial b) = s.polynomial (e b) :=
  Germ.coe_eq.mpr (.of_forall fun x => (Q.ev x b).symm)

theorem rational (b : FractionRing B) :
    Q.germs (t.rational b) = s.rational (scalars e b) := by
  have hr : Q.germs.comp t.rational = s.rational.comp (scalars e).toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors B)
    apply RingHom.ext
    intro x
    change Q.germs (t.rational (algebraMap B (FractionRing B) x)) =
      s.rational (scalars e (algebraMap B (FractionRing B) x))
    rw [t.rational_poly,scalars,IsFractionRing.ringEquivOfRingEquiv_algebraMap,s.rational_poly,
      Q.polynomial]
  exact RingHom.congr_fun hr b

end Change

end IET.Slide

end
