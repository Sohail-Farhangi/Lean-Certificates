module

public import IET.QuotientMatrix
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# From an almost-everywhere trace identity to a rational frame
The scalar ground field is a true fraction field. To handle the exceptional sets of
different denominators, evaluations take values in a germ ring, not at a fixed point.
No common conull set for every rational function is required.
-/

@[expose] public section

noncomputable section

namespace IET.QuotientLine

open Filter

variable {A Ω n : Type*} [CommRing A] [IsDomain A]

/-- The good-phase filter and polynomial specializations. -/
structure Law (A Ω : Type*) [CommRing A] where
  good : Filter Ω
  nonempty : good.NeBot
  ev : Ω → A →+* ℂ
  regular : ∀ p : A, p ≠ 0 → ∀ᶠ z in good, ev z p ≠ 0

namespace Law

variable (s : Law A Ω)

abbrev Values := Germ s.good ℂ

instance values_nontrivial : Nontrivial s.Values := by
  let : s.good.NeBot := s.nonempty
  exact Germ.instNontrivial

/-- Evaluate polynomials up to equality on the good filter. -/
def polynomial : A →+* s.Values where
  toFun p := Germ.ofFun fun z ↦ s.ev z p
  map_zero' := Germ.coe_eq.mpr (.of_forall fun z ↦ map_zero (s.ev z))
  map_one' := Germ.coe_eq.mpr (.of_forall fun z ↦ map_one (s.ev z))
  map_add' p q := Germ.coe_eq.mpr (.of_forall fun z ↦ map_add (s.ev z) p q)
  map_mul' p q := Germ.coe_eq.mpr (.of_forall fun z ↦ map_mul (s.ev z) p q)

theorem unit_poly (p : nonZeroDivisors A) : IsUnit (s.polynomial p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Germ.ofFun fun z ↦ (s.ev z p)⁻¹, ?_⟩
  apply Germ.coe_eq.mpr
  exact (s.regular p (nonZeroDivisors.coe_ne_zero p)).mono fun z hz ↦ mul_inv_cancel₀ hz

def rational : FractionRing A →+* s.Values := IsLocalization.lift s.unit_poly

theorem rational_poly (p : A) :
    s.rational (algebraMap A (FractionRing A) p) = s.polynomial p :=
  IsLocalization.lift_eq s.unit_poly p

abbrev valuesAlgebra : Algebra (FractionRing A) s.Values := s.rational.toAlgebra

/-- Regard a phase-indexed matrix as a matrix of germs. -/
def germs (J : Ω → Matrix n n ℂ) : Matrix n n s.Values :=
  Matrix.of fun i j ↦ Germ.ofFun fun z ↦ J z i j

variable [Fintype n] [DecidableEq n]

/-- A Laurent identity on the good phases is an exact rational trace identity. -/
theorem trace_relation (P : Matrix n n A) (q : A) (J : Ω → Matrix n n ℂ)
    (he : ∀ᶠ z in s.good, (P.map (s.ev z) * J z).trace = s.ev z q) :
    letI := s.valuesAlgebra
    (extend (FractionRing A) s.Values n (P.map (algebraMap A (FractionRing A))) *
      s.germs J).trace = algebraMap (FractionRing A) s.Values (algebraMap A (FractionRing A) q) := by
  let := s.valuesAlgebra
  have ht : extend (FractionRing A) s.Values n (P.map (algebraMap A (FractionRing A))) =
      P.map s.polynomial := by
    ext i j
    exact s.rational_poly (P i j)
  change _ = s.rational (algebraMap A (FractionRing A) q)
  rw [ht, s.rational_poly]
  let h : (Ω → ℂ) →+* s.Values := Germ.coeRingHom s.good
  have hh : (P.map s.polynomial * s.germs J).trace =
      h (fun z ↦ (P.map (s.ev z) * J z).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
    have hf : (fun z ↦ ∑ i, ∑ j, s.ev z (P i j) * J z j i) =
        ∑ i, ∑ j, (fun z ↦ s.ev z (P i j)) * (fun z ↦ J z j i) := by
      ext z
      simp only [Finset.sum_apply, Pi.mul_apply]
    rw [hf]
    simp only [map_sum, map_mul]
    rfl
  rw [hh]
  exact Germ.coe_eq.mpr he

theorem has_frame (P : Matrix n n A) (q : A) (hq : q ≠ 0) (J : Ω → Matrix n n ℂ)
    (he : ∀ᶠ z in s.good, (P.map (s.ev z) * J z).trace = s.ev z q) :
    letI := s.valuesAlgebra
    ∃ P₀, test (FractionRing A) (s.germs J) P₀ = 1 := by
  let := s.valuesAlgebra
  exact exists_frame (P.map (algebraMap A (FractionRing A))) (algebraMap A (FractionRing A) q)
    ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hq)
    (s.trace_relation P q J he)

end Law

end IET.QuotientLine

end
