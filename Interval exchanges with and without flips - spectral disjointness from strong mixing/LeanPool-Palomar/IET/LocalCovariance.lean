module

public import IET.LocalTransition

/-! # The expanding multiplier in the actual germ law -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Clock IET.Boundary IET.Prefix IET.Hierarchy Filter MeasureTheory Set Mixing ProbabilityTheory
open IET.QuotientLine
open scoped Topology Classical Matrix

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} {M : Mark T ι σ m c N k a t}

local notation "Ω" => X T ι σ m c N
local notation "Y" => Phase (Lattice a)
local notation "H" => Phase (Lattice t)

local instance (k : ℕ) : Countable (Multiplicative (Lattice k)) :=
  Multiplicative.ofAdd.surjective.countable

namespace Pairing

variable [Fact (0 < c)] {μ : Measure (X T ι σ m c N)} {L : ℝ}
variable (P : M.Pairing μ L)

local notation "Λ" => Clock.uniform (Lattice t)


def multiplier (x : Ω) : Polys k := AddMonoidAlgebra.single 0 (((base x).a⁻¹ : ℝ) : ℂ)

omit [Fact (0 < c)] in
theorem multiplier_ne (x : Ω) : multiplier (k := k) x ≠ 0 := by
  simp [multiplier,(base x).pos.ne']

omit [Fact (0 < c)] in
theorem multiplier_eval (x : Ω) (y : Y × H) :
    M.eval y (multiplier x) = (((base x).a⁻¹ : ℝ) : ℂ) := by
  change M.evalA y (AddMonoidAlgebra.single 0 _) = _
  rw [M.eval_single,wave_zero,mul_one]

set_option maxHeartbeats 750000 in
theorem J_step (x : Ω) (y : Y × H)
    (he : P.clean ((x,y.1),y.2) = P.G ((x,y.1),y.2))
    (he' : P.clean (M.skew ((x,y.1),y.2)) = P.G (M.skew ((x,y.1),y.2)))
    (hi : P.mass (M.S (x,y.1)) = P.mass (x,y.1))
    (hc : ∀ n : ℕ, P.G (M.skew^[n] ((x,y.1),y.2)) =
      M.F n ((x,y.1),y.2) * P.G ((x,y.1),y.2) * (M.F n ((x,y.1),y.2))ᴴ) :
    M.eval y (multiplier x) • P.J (shift x) (M.phaseChange x y) =
      (polynomial (M.gains x) (arrow x).word).map (M.eval y) * P.J x y *
        ((polynomial (-M.gains x) (arrow x).word).map (M.eval y))ᵀ := by
  let B := product M.E.π (M.θ y.1) y.2 (M.gains x) (arrow x).word
  let b := (base x).a⁻¹
  have hb : 0 < b := inv_pos.mpr (base x).pos
  have hn : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  let p : (Ω × Y) × H := ((x,y.1),y.2)
  have h₁ : M.F 1 p = M.A p := by rw [F_succ,F_zero,mul_one]; rfl
  have hA : M.A p = Mass.normalized B (state (shift x)).L.w (state x).L.w b := by
    unfold B
    rw [← Mass.split_matrix]
    rfl
  have hG : P.G (M.skew p) = M.F 1 p * P.G p * (M.F 1 p)ᴴ := hc 1
  rw [h₁,hA] at hG
  have hJ : P.J (shift x) (M.phaseChange x y) = (P.mass (M.S (x,y.1)))⁻¹ •
      Mass.ungauge (state (shift x)).L.w (P.clean (M.skew p)) := rfl
  rw [multiplier_eval,M.eval_product,M.eval_product,Clock.product_neg,hJ,hi,he',hG,
    Mass.ungauge_transport _ _ (state (shift x)).L.pos (state x).L.pos hb,J,he]
  rw [smul_comm, smul_inv_smul₀ hn,Matrix.mul_smul,Matrix.smul_mul]

variable [IsProbabilityMeasure μ]

theorem J_covariant (hμ : MeasurePreserving shift μ μ) (hr : ∀ᵐ x ∂μ, M.Ready x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂P.κ x,
      M.eval y (multiplier x) • P.J (shift x) (M.phaseChange x y) =
        (polynomial (M.gains x) (arrow x).word).map (M.eval y) * P.J x y *
          ((polynomial (-M.gains x) (arrow x).word).map (M.eval y))ᵀ := by
  have hs := M.skew_preserves hμ (hr.mono fun x hx => hx 0)
  have ht : MeasurePreserving Prod.fst ((μ ⊗ₘ M.kernel).prod Λ) (μ ⊗ₘ M.kernel) :=
    measurePreserving_fst
  have hc := P.joint_ae P.covariance
  have he := P.joint_ae P.clean_eq
  have he' := P.joint_ae (hs.quasiMeasurePreserving.ae P.clean_eq)
  have hi := P.joint_ae (ht.quasiMeasurePreserving.ae P.invariant)
  filter_upwards [hc,he,he',hi] with x hc he he' hi
  filter_upwards [hc,he,he',hi] with y hc he he' hi
  exact P.J_step x y he he' hi hc

theorem changes (hμ : MeasurePreserving shift μ μ) (hr : ∀ᵐ x ∂μ, M.Ready x) :
    ∀ᵐ x ∂μ, ∀ s s' : Law (Polys k) (Y × H),
      s.good = ae (P.κ x) → s.ev = M.eval →
      s'.good = ae (P.κ (shift x)) → s'.ev = M.eval →
      ∃ Q : Slide.Change s s' (M.polys x), ∀ᶠ y in s.good,
        s.ev y (multiplier x) • P.J (shift x) (Q.U y) =
          (polynomial (M.gains x) (arrow x).word).map (s.ev y) * P.J x y *
            ((polynomial (-M.gains x) (arrow x).word).map (s.ev y))ᵀ := by
  filter_upwards [P.κ_next hr,P.J_covariant hμ hr] with x hx hc s s' hg he hg' he'
  have hgood : Filter.map (M.phaseChange x) s.good = s'.good := by
    rw [hg,hg',MeasurableEquiv.map_ae,hx.map_eq]
  let Q : Slide.Change s s' (M.polys x) :=
    ⟨M.phaseChange x,hgood,fun y p => by rw [he,he']; exact M.eval_polys x y p⟩
  refine ⟨Q,?_⟩
  rw [hg,he]
  exact hc

end Pairing
end IET.Chart.Dynamics.Mark
end
