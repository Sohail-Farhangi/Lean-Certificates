module

public import IET.ClockCovariance

/-!
# The transported rational subquotient

A witness is a test taking the value one in the germ ring. No condition
links the choices at consecutive states. Covariance of the density on the
good event alone forces transport, even across different adapted bases.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open Filter IET.QuotientLine IET.Coefficient IET.Prefix
open scoped Matrix

variable {ι A D Ω Ψ Δ : Type*} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
  [AddCommGroup Δ] [Fintype ι] [DecidableEq ι]

structure Witness (s : Law A Ω) (J : Ω → Matrix ι ι ℂ) where
  C : Matrix ι ι (FractionRing A)
  normal : letI := s.valuesAlgebra
           test (FractionRing A) (s.germs J) C = 1

/-- The entire annihilator of the null tests. -/
def domain (s : Law A Ω) (J : Ω → Matrix ι ι ℂ) : Submodule (FractionRing A)
    (Matrix ι ι (FractionRing A)) :=
  letI := s.valuesAlgebra
  visible (FractionRing A) (s.germs J)

theorem Witness.normalized {s : Law A Ω} {J : Ω → Matrix ι ι ℂ} (W : Witness s J) :
    ∃ M ∈ domain s J, evalFrame W.C M = 1 :=
  letI := s.valuesAlgebra
  visible_one (s.germs J) W.normal

variable [IsDomain (Laurent Δ)] {s : Law (Laurent Δ) Ω} {t : Law D Ψ}
  {e : D ≃+* Laurent Δ} (Q : Change s t e)
  {u v u' v' : List ι} {w : ι → List ι} (m : Moves u v u' v' w)
  (g : ι → Δ)

theorem Change.tracks {q : Laurent Δ} (hq : q ≠ 0)
    {J : Ω → Matrix ι ι ℂ} {J' : Ψ → Matrix ι ι ℂ}
    (hJ : ∀ᶠ z in s.good, s.ev z q • J' (Q.U z) =
      (Prefix.polynomial g w).map (s.ev z) * J z * ((Prefix.polynomial (-g) w).map (s.ev z))ᵀ)
    (W : Witness s J) (W' : Witness t J') :
    let σ := Change.scalars e
    let φ := algebraMap (Laurent Δ) (FractionRing (Laurent Δ))
    ∀ M, (m.carry σ φ g M ∈ domain t J' ↔ M ∈ domain s J) ∧
      (M ∈ domain s J →
        σ (evalFrame W'.C (m.carry σ φ g M)) = φ q * evalFrame W.C M) ∧
      ∀ y, (m.carry σ φ g M).map σ *ᵥ m.reverse φ g y = B φ g w *ᵥ (M *ᵥ y) := by
  let := s.valuesAlgebra
  let := t.valuesAlgebra
  intro σ φ M
  have h := Q.covariance (Prefix.polynomial g w) (Prefix.polynomial (-g) w)ᵀ q hq J J' hJ
  have hn : φ q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Laurent Δ)
    (FractionRing (Laurent Δ)))).mpr hq
  have hσ : ∀ b, Q.germs (algebraMap (FractionRing D) t.Values b) =
      algebraMap (FractionRing (Laurent Δ)) s.Values (σ b) := Q.rational
  change (t.germs J').map Q.germs = (φ q)⁻¹ •
    (extend _ s.Values ι (B φ g w) * s.germs J * extend _ s.Values ι (B φ (-g) w)ᵀ) at h
  refine ⟨m.carry_visible σ Q.germs hσ φ g Q.injective hn (s.germs J) (t.germs J') h M,
    ?_,m.carry_hom σ φ g M⟩
  exact m.carry_scalar σ Q.germs hσ φ g hn (s.germs J) (t.germs J') h W.normal W'.normal M

end IET.Slide

end
