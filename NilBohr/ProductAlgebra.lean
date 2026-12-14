module

public import NilBohr.ProductRounding
public import NilBohr.WeightedInverse

/-!
# Weighted polynomial maps on the product group

Successive differences of a strictly increasing list give the
adjacent weights of each block. Their partial sums telescope, so the
weight of position (i,j) is a(j) − a(i).
-/

@[expose] public section
noncomputable section
namespace NilBohr.MatrixProduct

open Polynomial PolynomialRounding WeightedMatrices CanonicalRepresentative
open WeightedInverse MatrixPolynomialOscillation LeadingCoefficientControl

variable {m : ℕ} {n : Fin m → ℕ}

def H (a : Weights n) : Set (Curves n) :=
  {A | (∀ s, UnitUpper (A s)) ∧ (∀ s, DegreeBound (a s) (A s))}

def mul (A B : G n) : G n :=
  fun s => ⟨(A s).val * (B s).val, unitUpper_mul _ _ (A s).property (B s).property⟩

def δ (a : Weights n) (u : ℝ) (B : G n) : G n :=
  fun s => ⟨dilate (a s) u (B s).val, unitUpper_dilate _ _ _ (B s).property⟩

def τ (a : Weights n) (A : Curves n) (hA : A ∈ H a) : G n :=
  fun s => ⟨extract (a s) (A s), unitUpper_extract _ _ (hA.1 s)⟩

def reparam (A : Curves n) (b q : ℝ) : Curves n := fun s => affine (A s) b q

theorem mul_mem {a : Weights n} (ha : ∀ s, Monotone (a s))
    {A B : Curves n} (hA : A ∈ H a) (hB : B ∈ H a) : A * B ∈ H a :=
  ⟨fun s => unitUpper_mul _ _ (hA.1 s) (hB.1 s),
    fun s => degreeBound_mul _ (ha s) _ _ (hA.1 s).1 (hB.1 s).1 (hA.2 s) (hB.2 s)⟩

theorem inverse_mem {a : Weights n} (ha : ∀ s, Monotone (a s))
    {A : Curves n} (hA : A ∈ H a) : ∃ B ∈ H a, A * B = 1 ∧ B * A = 1 := by
  choose B hB hdB hr hl using fun s =>
    polynomial_inverse_closed _ (ha s) _ (hA.1 s) (hA.2 s)
  exact ⟨B,⟨hB,hdB⟩,funext hr,funext hl⟩

theorem reparam_mem {a : Weights n} {A : Curves n} (hA : A ∈ H a) (b q : ℝ) :
    reparam A b q ∈ H a :=
  ⟨fun s => unitUpper_affine _ (hA.1 s) b q,
    fun s => degreeBound_affine _ _ (hA.2 s) b q⟩

theorem dilation_automorphism (a : Weights n) (ha : ∀ s, Monotone (a s))
    (u : ℝ) (hu : u ≠ 0) :
    Function.Bijective (δ a u) ∧ ∀ A B : G n, δ a u (mul A B) = mul (δ a u A) (δ a u B) := by
  have left : Function.LeftInverse (δ a u⁻¹) (δ a u) :=
    fun A => funext fun s => Subtype.ext (dilate_inv _ _ hu (A s).val)
  have right : Function.RightInverse (δ a u⁻¹) (δ a u) :=
    fun A => funext fun s => Subtype.ext
      ((PaperMatrix.dilation_automorphism _ (ha s) u hu).2.2.2 (A s).val)
  exact ⟨⟨left.injective,right.surjective⟩, fun A B => funext fun s =>
    Subtype.ext (dilate_mul _ (ha s) u _ _ (A s).property.1 (B s).property.1)⟩

/-- The two identities of (3.5). -/
theorem tau_mul {a : Weights n} (ha : ∀ s, Monotone (a s))
    {A B : Curves n} (hA : A ∈ H a) (hB : B ∈ H a) :
    τ a (A * B) (mul_mem ha hA hB) = mul (τ a A hA) (τ a B hB) :=
  funext fun s => Subtype.ext
    (extract_mul _ (ha s) _ _ (hA.1 s).1 (hB.1 s).1 (hA.2 s) (hB.2 s))

theorem tau_reparam {a : Weights n} {A : Curves n} (hA : A ∈ H a)
    (b q : ℝ) (hq : q ≠ 0) :
    τ a (reparam A b q) (reparam_mem hA b q) = δ a q (τ a A hA) :=
  funext fun s => Subtype.ext (extract_affine _ _ (hA.2 s) b q hq)

def constCurve (A : G n) : Curves n := fun s => constantMatrix (A s).val

theorem const_mem (a : Weights n) (A : G n) : constCurve A ∈ H a := by
  refine ⟨fun s => unitUpper_constantMatrix _ (A s).property, ?_⟩
  intro s i j
  simp [constCurve,constantMatrix]

theorem tau_constant (a : Weights n) (ha : ∀ s, StrictMono (a s))
    (A : G n) : ∀ s, (τ a (constCurve A) (const_mem a A) s).val = 1 :=
  fun s => extract_constant _ (ha s) _ (A s).property.1 (A s).property.2

/-- The simultaneous canonical representative in §3.3. -/
def correction (A : G n) : Γ n := fun s =>
  let h := chosenCorrection_spec (A s).val (fun _ _ => -(1/2 : ℝ)) (A s).property
  ⟨_,h.1,h.2.1⟩

def rep (A : G n) : G n := translate A (correction A)

def Centered (A : G n) : Prop := ∀ p, entries A p ∈ Set.Ico (-(1/2 : ℝ)) (1/2)

theorem centered_iff (A : G n) :
    Centered A ↔ ∀ s, InUnitBox (fun _ _ => -(1/2 : ℝ)) (A s).val := by
  have he : -(1/2 : ℝ) + 1 = 1/2 := by norm_num
  constructor
  · intro h s i j hij
    rw [he]
    exact h ⟨s,⟨(i,j),hij⟩⟩
  · rintro h ⟨s,⟨⟨i,j⟩,hij⟩⟩
    simpa only [he,entries] using h s i j hij

theorem centered_rep (A : G n) : Centered (rep A) :=
  (centered_iff _).mpr fun s => canonicalRep_mem_box _ _ (A s).property

theorem unique_correction (A : G n) : ∃! C : Γ n, Centered (translate A C) := by
  refine ⟨correction A,centered_rep A,?_⟩
  intro C hC
  funext s
  exact Subtype.ext (canonical_correction_unique _ _ _ _ (A s).property
    (C s).property.1 (correction A s).property.1
    (C s).property.2 (correction A s).property.2
    ((centered_iff _).mp hC s) ((centered_iff _).mp (centered_rep A) s))

theorem rep_translate (A : G n) (C : Γ n) : rep (translate A C) = rep A :=
  funext fun s => Subtype.ext (canonicalRep_mul_lattice _ _ (fun _ _ => -(1/2 : ℝ))
    (A s).property (C s).property.1 (C s).property.2)

end NilBohr.MatrixProduct
