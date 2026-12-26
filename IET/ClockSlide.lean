module

public import IET.ClockWords
public import IET.BoundaryElementary
public import IET.PathMoveAction
public import IET.VertexKernel
public import IET.KernelMatrix

/-!
# The actual Laurent prefix action in endpoint coordinates

We work with a ring map from the full Laurent algebra into a field.
The fraction field embedding is the intended application. The action
for inverted characters is the very same prefix polynomial evaluated
on the negative letter gains.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Coefficient IET.Endpoint IET.Vertex AddMonoidAlgebra
open scoped Matrix

variable {ι Δ F : Type*} [AddCommGroup Δ] [Field F]

@[local simp] theorem single_zero_one : (single (0 : Δ) (1 : ℂ)) = 1 := rfl

def monomial (a : Δ) : (Laurent Δ)ˣ where
  val := single a 1
  inv := single (-a) 1
  val_inv := by simp
  inv_val := by simp

def weight (φ : Laurent Δ →+* F) : Multiplicative Δ →* Fˣ where
  toFun a := Units.map φ.toMonoidHom (monomial a.toAdd)
  map_one' := by apply Units.ext; simp [monomial]
  map_mul' a b := by
    apply Units.ext
    change φ (single (a.toAdd+b.toAdd) 1) = φ (single a.toAdd 1) * φ (single b.toAdd 1)
    rw [← map_mul]
    simp

def labels (φ : Laurent Δ →+* F) (g : ι → Δ) (i : ι) : Fˣ :=
  weight φ (.ofAdd (g i))

theorem label_val (φ : Laurent Δ →+* F) (g : ι → Δ) (i : ι) :
    (labels φ g i : F) = φ (single (g i) 1) := rfl

theorem labels_neg (φ : Laurent Δ →+* F) (g : ι → Δ) :
    labels φ (-g) = invGain (labels φ g) := by
  funext i
  simp only [labels,Pi.neg_apply,ofAdd_neg,map_inv,invGain]

def next (g : ι → Δ) (w : ι → List ι) (i : ι) := Prefix.gain g (w i)

theorem next_neg (g : ι → Δ) (w : ι → List ι) : next (-g) w = -next g w := by
  funext i
  change ((w i).map (-g)).sum = -((w i).map g).sum
  induction w i with
  | nil => simp
  | cons a u ih => simp [ih,add_comm]

theorem next_comp (g : ι → Δ) (w v : ι → List ι) :
    next g (fun i => (v i).flatMap w) = next (next g w) v := by
  funext i
  change Prefix.gain g ((v i).flatMap w) = Prefix.gain (next g w) (v i)
  induction v i with
  | nil => simp [Prefix.gain]
  | cons a u ih =>
    simp only [Prefix.gain,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    rfl

variable [DecidableEq ι]

def word (a b j : ι) : ι → List ι := fun i => if i = j then [b,a] else [i]

theorem labels_step (φ : Laurent Δ →+* F) (g : ι → Δ) (a b j : ι) :
    labels φ (next g (word a b j)) = gain (labels φ g) a b j := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [gain,labels,next,Prefix.gain,word,ofAdd_add]
  · simp [gain,labels,next,Prefix.gain,word,hi]

def B (φ : Laurent Δ →+* F) (g : ι → Δ) (w : ι → List ι) : Matrix ι ι F :=
  (Prefix.polynomial g w).map φ

variable [Fintype ι]

theorem step_action (φ : Laurent Δ →+* F) (g : ι → Δ) (a b j : ι) (x : ι → F) :
    B φ g (word a b j) *ᵥ x = prefixAct (labels φ g) a b j x := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  by_cases hi : i = j
  · subst i
    simp [B,Prefix.polynomial,Prefix.series,Prefix.starts,word,
      prefixAct,apply_ite φ,ite_mul,add_mul,Finset.sum_add_distrib,label_val]
  · simp [B,Prefix.polynomial,Prefix.series,Prefix.starts,word,hi,prefixAct,apply_ite φ,ite_mul]

theorem step_unit (g : ι → Δ) (a b j : ι) (hab : a ≠ b) (hj : j = a ∨ j = b) :
    IsUnit (Prefix.polynomial g (word a b j)) := by
  have hfixed (i : ι) (hi : i ≠ j) (k : ι) :
      Prefix.polynomial g (word a b j) i k = if i = k then 1 else 0 := by
    simp [Prefix.polynomial,Prefix.series,Prefix.starts,word,hi]
  rcases hj with rfl | rfl
  · refine Prefix.elementary_unit _ _ _ hab _ 1 (monomial (g b)).isUnit hfixed ?_
    intro k
    simp [Prefix.polynomial,Prefix.series,Prefix.starts,word,monomial,add_comm]
  · refine Prefix.elementary_unit _ _ _ hab.symm 1 (single (g j) 1) isUnit_one hfixed ?_
    intro k
    simp [Prefix.polynomial,Prefix.series,Prefix.starts,word]

theorem B_comp (φ : Laurent Δ →+* F) (g : ι → Δ) (w v : ι → List ι) :
    B φ g (fun i => (v i).flatMap w) = B φ (next g w) v * B φ g w := by
  rw [B,Prefix.polynomial_substitution,Matrix.map_mul]
  rfl

/-- The degree-zero differential commutes with a prefix matrix. -/
theorem B_cob (φ : Laurent Δ →+* F) (g : ι → Δ) (w : ι → List ι) :
    B φ g w *ᵥ cob (labels φ g) = cob (labels φ (next g w)) := by
  have h (u : List ι) (a : Δ) :
      (∑ i, φ (Prefix.series g u a i) * cob (labels φ g) i) =
        φ (single (a + Prefix.gain g u) 1) - φ (single a 1) := by
    induction u generalizing a with
    | nil => simp [Prefix.series,Prefix.starts,Prefix.gain]
    | cons b u ih =>
      simp only [Prefix.series_cons, map_add, add_mul, Finset.sum_add_distrib, ih]
      have he : Prefix.gain g (b::u) = g b + Prefix.gain g u := by simp [Prefix.gain]
      rw [he,← add_assoc]
      simp only [apply_ite φ,map_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
        ite_true,cob,label_val]
      rw [mul_sub,← map_mul]
      simp only [single_mul_single,mul_one]
      ring
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  simpa only [zero_add,single_zero_one,map_one] using! h (w i) 0

end IET.Slide

end
