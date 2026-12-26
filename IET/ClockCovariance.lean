module

public import IET.ClockGerm
public import IET.ClockSemilinear

/-!
# Numerical backward covariance gives covariance of rational germs

Multiplying by the scalar first avoids any division in a ring of germs
that may contain zero divisors.
-/

@[expose] public section
noncomputable section

namespace IET.Slide.Change

open Filter IET.QuotientLine

variable {A B Ω Ψ ι : Type*} [CommRing A] [CommRing B] [Fintype ι] (s : Law A Ω)

theorem germs_mul (M N : Ω → Matrix ι ι ℂ) :
    s.germs (fun z => M z * N z) = s.germs M * s.germs N := by
  ext i j
  let f : (Ω → ℂ) →+* s.Values := Germ.coeRingHom s.good
  have h : (fun z => (M z * N z) i j) =
      ∑ k, (fun z => M z i k) * (fun z => N z k j) := by
    ext z
    simp [Matrix.mul_apply]
  change f (fun z => (M z * N z) i j) = _
  rw [h,map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact map_mul f _ _

omit [Fintype ι] in
theorem germs_smul (q : A) (M : Ω → Matrix ι ι ℂ) :
    s.germs (fun z => s.ev z q • M z) = s.polynomial q • s.germs M := rfl

variable [IsDomain A] [DecidableEq ι]

theorem germs_ev (P : Matrix ι ι A) :
    letI := s.valuesAlgebra
    s.germs (fun z => P.map (s.ev z)) =
      extend (FractionRing A) s.Values ι (P.map (algebraMap A (FractionRing A))) := by
  ext i j
  exact (s.rational_poly _).symm

variable {s : Law A Ω} {t : Law B Ψ} {e : B ≃+* A} (Q : Change s t e)

theorem covariance (P D : Matrix ι ι A) (q : A) (hq : q ≠ 0)
    (J : Ω → Matrix ι ι ℂ) (J' : Ψ → Matrix ι ι ℂ)
    (hJ : ∀ᶠ z in s.good, s.ev z q • J' (Q.U z) =
      P.map (s.ev z) * J z * D.map (s.ev z)) :
    letI := s.valuesAlgebra
    let φ := algebraMap A (FractionRing A)
    let L := extend (FractionRing A) s.Values ι
    (t.germs J').map Q.germs = (φ q)⁻¹ • (L (P.map φ) * s.germs J * L (D.map φ)) := by
  let := s.valuesAlgebra
  intro φ L
  have he : s.germs (fun z => s.ev z q • J' (Q.U z)) =
      s.germs (fun z => P.map (s.ev z) * J z * D.map (s.ev z)) := by
    ext i j
    apply Germ.coe_eq.mpr
    exact hJ.mono fun z hz => congrArg (fun M : Matrix ι ι ℂ => M i j) hz
  rw [germs_smul,germs_mul,germs_mul,germs_ev,germs_ev] at he
  have hn : φ q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hq
  apply (eq_inv_smul_iff₀ hn).mpr
  ext i j
  rw [Matrix.smul_apply,Algebra.smul_def]
  change s.rational (φ q) * _ = _
  rw [s.rational_poly]
  exact congrArg (fun M : Matrix ι ι s.Values => M i j) he

end IET.Slide.Change

end
