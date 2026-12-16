module

public import NilBohr.PolynomialReduction
public import NilBohr.AlweissTowerDefs

/-!
# Weighted polynomial unitriangular groups

The group consists of real polynomial matrices with triangular degree
bounds, with the topology of evaluation at all real times. Integer-valued
matrices form a cocompact lattice. For our tower construction we only need
compactness for subgroups containing the integer-valued matrices.
-/

@[expose] public section
noncomputable section

namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding SizeFunction TriangularReturns
open WeightedInverse BoundedStepRounding PolynomialReduction TopologicalSpace

variable {n : ℕ} {a : Fin n → ℕ}

structure G {a : Fin n → ℕ} (h : Monotone a) where
  mat : PMat n
  upper : UnitUpper mat
  bound : DegreeBound a mat

variable {h : Monotone a}

@[ext] theorem G.ext {A B : G h} (e : A.mat = B.mat) : A = B := by
  cases A
  cases B
  cases e
  rfl

instance : Group (G h) where
  one := ⟨1, unitUpper_one, degreeBound_one a⟩
  mul A B := ⟨A.mat * B.mat, unitUpper_mul _ _ A.upper B.upper,
    degreeBound_mul a h _ _ A.upper.1 B.upper.1 A.bound B.bound⟩
  inv A := ⟨inverseSeries A.mat, inverseSeries_unitUpper _ A.upper,
    inverseSeries_degreeBound a h _ A.upper A.bound⟩
  one_mul A := G.ext (one_mul A.mat)
  mul_one A := G.ext (mul_one A.mat)
  mul_assoc A B C := G.ext (mul_assoc A.mat B.mat C.mat)
  inv_mul_cancel A := G.ext (inverseSeries_mul _ A.upper)

def val (A : G h) (t : ℝ) : Mat n := evalMat A.mat t

theorem unit_val (A : G h) (t : ℝ) : UnitUpper (val A t) := unitUpper_evalMat _ A.upper _

@[simp] theorem val_mul (A B : G h) (t : ℝ) :
    val (A * B) t = val A t * val B t := evalMat_mul A.mat B.mat t

@[simp] theorem val_one (t : ℝ) : val (1 : G h) t = 1 := by
  ext i j
  change ((1 : PMat n) i j).eval t = _
  by_cases e : i = j <;> simp [Matrix.one_apply, e]

theorem val_ext {A B : G h} (he : ∀ t, val A t = val B t) : A = B := by
  apply G.ext
  apply Matrix.ext
  intro i j
  exact Polynomial.funext fun t => congrFun (congrFun (he t) i) j

@[simp] theorem val_inv (A : G h) (t : ℝ) :
    val A⁻¹ t = inverseSeries (val A t) := by
  calc
    _ = val A⁻¹ t * (val A t * inverseSeries (val A t)) := by
      rw [mul_inverseSeries _ (unit_val A t), mul_one]
    _ = _ := by rw [← mul_assoc, ← val_mul, inv_mul_cancel, val_one, one_mul]

instance : TopologicalSpace (G h) := induced val inferInstance

theorem continuous_val (t : ℝ) : Continuous (fun A : G h => val A t) :=
  (continuous_apply t).comp (show Continuous (@val n a h) from continuous_induced_dom)

theorem continuous_to_group {X : Type*} [TopologicalSpace X] (f : X → G h)
    (hf : ∀ t : ℝ, Continuous (fun x => val (f x) t)) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi hf)

instance : IsTopologicalGroup (G h) where
  continuous_mul := by
    apply continuous_to_group
    intro t
    simp only [val_mul]
    exact ((continuous_val t).comp continuous_fst).mul ((continuous_val t).comp continuous_snd)
  continuous_inv := by
    apply continuous_to_group
    intro t
    simp only [val_inv, inverseSeries]
    apply continuous_finsetSum
    intro k _
    exact (continuous_const.sub (continuous_val t)).pow k

def move (b : ℝ) (A : G h) : G h :=
  ⟨affine A.mat b 1, unitUpper_affine _ A.upper _ _, degreeBound_affine a _ A.bound _ _⟩

@[simp] theorem val_move (b t : ℝ) (A : G h) : val (move b A) t = val A (b + t) := by
  unfold move val
  simp only [evalMat_affine, one_mul]

@[simp] theorem move_mul (b : ℝ) (A B : G h) : move b (A * B) = move b A * move b B :=
  val_ext fun t => by simp

theorem continuous_move (b : ℝ) : Continuous (move (h := h) b) :=
  continuous_to_group _ fun t => by simp only [val_move]; exact continuous_val _

def shift : G h ≃ₜ G h where
  toFun := move 1
  invFun := move (-1)
  left_inv A := val_ext fun t => by simp
  right_inv A := val_ext fun t => by simp
  continuous_toFun := continuous_move _
  continuous_invFun := continuous_move _

theorem shift_mul (A B : G h) : shift (A * B) = shift A * shift B := move_mul _ _ _

theorem shift_iterate (A : G h) (d : ℕ) (t : ℝ) :
    val (shift^[d] A) t = val A (d + t) := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change val (move 1 _) _ = _
    rw [val_move, ih, Nat.cast_add, Nat.cast_one, add_assoc]

abbrev Data (a : Fin n → ℕ) := (i j : Fin n) → Fin (a j - a i + 1) → ℝ

def pack (h : Monotone a) (c : Data a) : G h where
  mat i j := if i < j then coefficientPolynomial _ (c i j) else (1 : PMat n) i j
  upper := by
    constructor
    · intro i j hji
      simp [not_lt_of_ge hji.le, hji.ne']
    · intro i
      simp
  bound := by
    intro i j
    by_cases e : i < j
    · simp only [ite_eq_left e]
      exact coefficientPolynomial_natDegree_le _ _
    · simp only [ite_eq_right e]
      exact degreeBound_one a _ _

theorem continuous_pack (h : Monotone a) : Continuous (pack h) := by
  apply continuous_to_group
  intro t
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i < j
  · simp only [val, evalMat, pack, ite_eq_left hij, coefficientPolynomial_eval]
    apply continuous_finsetSum
    intro l _
    have hc : Continuous (fun c : Data a => c i) := continuous_apply i
    have hd : Continuous (fun c : Data a => c i j) := (continuous_apply j).comp hc
    have he : Continuous (fun c : Data a => c i j l) := (continuous_apply l).comp hd
    exact he.mul continuous_const
  · simp only [val, evalMat, pack, ite_eq_right hij]
    exact continuous_const

theorem compact_quot (H : Subgroup (G h))
    (hh : ∀ A : G h, IntegerValued A.mat → A ∈ H) : CompactSpace (G h ⧸ H) := by
  classical
  let f : Data a → G h ⧸ H := fun c => (pack h c : G h ⧸ H)
  have hf : Continuous f := QuotientGroup.continuous_mk.comp (continuous_pack h)
  have he : f '' Set.Icc 0 1 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨C, hC, hdC, hiC, hb⟩ := bounded_correction a h A.mat A.upper A.bound
    let B : G h := ⟨C, hC, hdC⟩
    let Q := A * B
    let c : Data a := fun i j k => if i < j then (Q.mat i j).coeff k else 0
    have hc (i j : Fin n) (k : Fin (a j - a i + 1)) : c i j k ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases e : i < j
      · rw [show c i j k = (Q.mat i j).coeff k from ite_eq_left e]
        exact hb i j e k
      · simp [c, e]
    refine ⟨c, ⟨fun i j k => (hc i j k).1, fun i j k => (hc i j k).2⟩, ?_⟩
    have hpack : pack h c = Q := by
      apply G.ext
      apply Matrix.ext
      intro i j
      rcases lt_trichotomy i j with e | rfl | e
      · have hcoe : c i j = Polynomial.toFn _ (Q.mat i j) := by
          funext k
          exact ite_eq_left e
        simp only [pack, ite_eq_left e, hcoe]
        exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (Q.bound i j))
      · simp [pack, Q.upper.2 i]
      · simp [pack, not_lt_of_ge e.le, Q.upper.1 i j e, e.ne']
    change (pack h c : G h ⧸ H) = (A : G h ⧸ H)
    rw [hpack]
    symm
    apply QuotientGroup.eq.mpr
    rw [show Q = A * B from rfl, inv_mul_cancel_left]
    exact hh _ hiC
  exact ⟨he ▸ isCompact_Icc.image hf⟩

end NilBohr.PolyGroup
