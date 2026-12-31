module

public import PMix.RealPlaces
public import PMix.TupleForms
public import PMix.DeepRun
public import PMix.ExponentialGap

/-! # Combining the archimedean estimates for sparse tuples -/
@[expose] public section
noncomputable section
open NumberField Height Finset Filter PMix.Rounding
open scoped Classical
namespace PMix.Arithmetic

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
  {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} {l a b : ℝ}
  {v : Fin d → K} {β : K} {Q : ℕ}

/-- All algebraic inputs for the scalar counting lemma. The embedding
at w gives the exponentially small factor; σ is the escape place. -/
structure PlaceData (D : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → K) (β : K) (l : ℝ) where
  left : Eigen D l
  right : RightEigen D v β
  hl : 1 < l
  iv : ∀ i, IsIntegral ℤ (v i)
  ib : IsIntegral ℤ β
  iu : IsIntegral ℤ β⁻¹
  inj : ∀ k : Fin d → ℤ, k ≠ 0 → evalRow v k ≠ 0
  pos : ∀ s, 0 < realPlace s β
  w : InfinitePlace K
  hb : 1 < realPlace w β
  ne : realPlace w β ≠ l
  σ : K →+* ℝ
  escape : σ β = l⁻¹

def cost (v : Fin d → K) (l b : ℝ) :=
  ∏ w : InfinitePlace K, traceFactor (realPlace w) v l b

def growth (β : K) :=
  ∏ w : InfinitePlace K, max 1 (realPlace w β)⁻¹

namespace PlaceData

variable (P : PlaceData D v β l) (s : Separated v β l a b Q)

omit [NumberField K] in
include P in
theorem nonzero : β ≠ 0 := by
  intro h
  have h₀ := P.hb
  rw [congrArg (realPlace P.w) h, map_zero] at h₀
  exact not_lt_of_ge zero_le_one h₀

def forms {h : ℕ} (c : Fin h → K) (w : InfinitePlace K) (i : Fin (h+1)) :=
  tupleForms (if w = P.w then c else 0) i

omit [NumberField K] in
theorem forms_independent {h : ℕ} (c : Fin h → K) (w : InfinitePlace K) :
    LinearIndependent K (P.forms c w) := tupleForms_independent _

def pt (n : ℕ) := powerTuple β (traceVal v β l (s.x n) (s.u n)) (s.t n)

include P in
theorem point_product (n : ℕ) :
    archProduct (P.forms s.c) (pt s n) =
      ∏ w : InfinitePlace K,
        |realPlace w (traceVal v β l (s.x n) (if w = P.w then Q * s.m n else s.u n))| := by
  have hunit : ∏ w : InfinitePlace K, w (β⁻¹) ^ w.mult = 1 := by
    simp only [IsTotallyReal.mult_eq, pow_one]
    exact arch_unit (inv_ne_zero P.nonzero) P.iu (by simpa using P.ib)
  unfold archProduct forms pt
  rw [tupleForms_prod_switch InfinitePlace.mult P.w s.c β (traceVal v β l (s.x n))
    (s.t n) hunit (s.eqn n)]
  simp only [IsTotallyReal.mult_eq, pow_one, place_eq_abs]

theorem prod_est (n : ℕ) :
    archProduct (P.forms s.c) (pt s n) ≤
      cost v l b * growth β ^ (2*s.m n) * (realPlace P.w β)⁻¹ ^ (Q*s.m n) := by
  rw [P.point_product]
  exact trace_prod_switch_le univ realPlace P.left P.right P.hl (fun w _ ↦ P.pos w)
    (mem_univ P.w) P.hb.le P.ne (s.ann n).2 (s.early n).2 _

include P in
theorem height_est (hQ : 3 < Q) (n : ℕ) :
    enlarged (pt s n) ≤ cost v l b * growth β ^ (Q*s.m n) := by
  have hu := (s.early n).2.trans (Nat.mul_le_mul_right (s.m n) (show 2 ≤ Q by omega))
  rw [enlarged_eq]
  exact powerTuple_trace_prod_le univ realPlace P.left P.right P.hl (fun w _ ↦ P.pos w)
    (s.ann n).2 hu (s.last n)

end PlaceData
end PMix.Arithmetic
