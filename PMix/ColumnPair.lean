module

public import PMix.BladeTest
public import PMix.Flags

/-! # Compact normal forms of decomposable column tests -/
@[expose] public section
noncomputable section
open Matrix Set
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {a b x y : Row k} {i j : Fin k}

def pairs (k : ℕ) : Set (Row k × Row k) :=
  Metric.closedBall 0 1 ∩ {z | 1 ≤ ‖cross z.1 z.2‖}

theorem pairs_compact (k : ℕ) : IsCompact (pairs k) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (cross_cont k).norm)

theorem pairs_ne {z : Row k × Row k} (hz : z ∈ pairs k) : cross z.1 z.2 ≠ 0 := by
  intro he
  have hh : 1 ≤ ‖cross z.1 z.2‖ := hz.2
  rw [he,norm_zero] at hh
  exact zero_lt_one.not_ge hh

def pivotA (a b : Row k) (i j : Fin k) :=
  fun t ↦ cross a b t j / cross a b i j

def pivotB (a b : Row k) (i j : Fin k) :=
  fun t ↦ cross a b i t / cross a b i j

theorem pivot_cross (hc : cross a b i j ≠ 0) :
    cross (pivotA a b i j) (pivotB a b i j) = (cross a b i j)⁻¹ • cross a b := by
  funext r t
  have hp : cross a b r j * cross a b i t - cross a b t j * cross a b i r =
      cross a b i j * cross a b r t := by simp only [cross]; ring
  change cross a b r j / cross a b i j * (cross a b i t / cross a b i j) -
    cross a b t j / cross a b i j * (cross a b i r / cross a b i j) =
      (cross a b i j)⁻¹ * cross a b r t
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div,hp,mul_div_mul_left _ _ hc,div_eq_inv_mul]

theorem swap_test (a b x y : Row k) :
    test a b (cross x y) = test x y (cross a b) := by
  rw [test_cross,test_cross,dotProduct_comm x a,dotProduct_comm y b,
    dotProduct_comm y a,dotProduct_comm x b]
  ring

theorem pair_normal (hc : cross a b i j ≠ 0)
    (h : ∀ r t, |cross a b r t| ≤ |cross a b i j|) :
    ∃ z ∈ pairs k, ∀ x y, |test a b (cross x y)| =
      |cross a b i j| * |test z.1 z.2 (cross x y)| := by
  refine ⟨(pivotA a b i j,pivotB a b i j),⟨?_,?_⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    apply max_le
    · apply bound_row zero_le_one
      intro r
      change |cross a b r j / cross a b i j| ≤ 1
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hc)).mpr (h _ _)
    · apply bound_row zero_le_one
      intro r
      change |cross a b i r / cross a b i j| ≤ 1
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hc)).mpr (h _ _)
  · change 1 ≤ ‖cross (pivotA a b i j) (pivotB a b i j)‖
    rw [pivot_cross hc]
    apply le_trans _ (abs_blade _ i j)
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ hc,abs_one]
  · intro x y
    dsimp only
    rw [swap_test,swap_test (pivotA _ _ _ _),pivot_cross hc,map_smul,smul_eq_mul,
      abs_mul,abs_inv,← mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr hc),one_mul]

end PMix.Wedge
