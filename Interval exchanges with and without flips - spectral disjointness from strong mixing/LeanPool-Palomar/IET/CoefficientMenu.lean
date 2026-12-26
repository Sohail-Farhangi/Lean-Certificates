module

public import IET.CoefficientRecurrence
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Mul

/-! # Finite menus of Laurent coefficients

The exponents of long products need not stay in a bounded region. A fixed
endpoint factor has finitely many terms, and each such term selects just one
coefficient of the long product. Summing over those choices accounts for
collisions even when the exponents of the endpoint terms vary arbitrarily.
-/

@[expose] public section

noncomputable section

open Set Filter

namespace IET.Coefficient

variable {Y : Type*} [TopologicalSpace Y] {G : Type*}
  {C : Set ℕ} {u : ℕ → Y}

abbrev Laurent (G : Type*) := AddMonoidAlgebra ℂ G

/-- Each coefficient of each polynomial along the chosen visits is obtained
by evaluating one of finitely many continuous functions of the target data. -/
def Menu (C : Set ℕ) (u : ℕ → Y) (A : ℕ → Laurent G) : Prop :=
  ∃ S : Set (Y → ℂ), S.Finite ∧ (∀ f ∈ S, Continuous f) ∧
    ∀ n ∈ C, ∀ d, ∃ f ∈ S, f (u n) = (A n).coeff d

/-- A fixed finite list of endpoint terms with possibly moving exponents. -/
def Sparse (C : Set ℕ) (u : ℕ → Y) (P : ℕ → Laurent G) : Prop :=
  ∃ (s : Finset G) (a : G → Y → ℂ) (p : ℕ → G → G), (∀ g, Continuous (a g)) ∧
    ∀ n ∈ C, P n = ∑ g ∈ s, AddMonoidAlgebra.single (p n g) (a g (u n))

variable {A B P : ℕ → Laurent G}

theorem Menu.of_finite {D : Set ℂ} (hD : D.Finite)
    (hA : ∀ n ∈ C, ∀ g, (A n).coeff g ∈ D) : Menu C u A := by
  refine ⟨(fun z : ℂ => fun _ : Y => z) '' D, hD.image _, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact continuous_const
  · exact fun n hn g => ⟨_, ⟨_, hA n hn g, rfl⟩, rfl⟩

theorem Menu.congr (hA : Menu C u A) (h : ∀ n ∈ C, A n = B n) : Menu C u B := by
  obtain ⟨S, hs, hf, ha⟩ := hA
  exact ⟨S, hs, hf, fun n hn g => by rw [← h n hn]; exact ha n hn g⟩

section
variable [AddCommGroup G]

theorem Menu.add (hA : Menu C u A) (hB : Menu C u B) :
    Menu C u (fun n => A n + B n) := by
  obtain ⟨S, hs, hf, ha⟩ := hA
  obtain ⟨T, ht, hg, hb⟩ := hB
  refine ⟨(fun p : (Y → ℂ) × (Y → ℂ) => p.1 + p.2) '' (S ×ˢ T),
    (hs.prod ht).image _, ?_, ?_⟩
  · rintro _ ⟨⟨f, g⟩, ⟨h₁, h₂⟩, rfl⟩
    exact (hf f h₁).add (hg g h₂)
  · intro n hn d
    obtain ⟨f, h₁, he⟩ := ha n hn d
    obtain ⟨g, h₂, he'⟩ := hb n hn d
    refine ⟨_, ⟨⟨f, g⟩, ⟨h₁, h₂⟩, rfl⟩, ?_⟩
    exact congrArg₂ (· + ·) he he'

theorem Menu.sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → Laurent G)
    (h : ∀ i ∈ s, Menu C u (f i)) : Menu C u (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Menu.of_finite (Set.finite_singleton 0) (by simp)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Menu.mul_single (hA : Menu C u A) (p : ℕ → G) {a : Y → ℂ} (ha : Continuous a) :
    Menu C u (fun n => A n * AddMonoidAlgebra.single (p n) (a (u n))) := by
  obtain ⟨S, hs, hf, hv⟩ := hA
  refine ⟨(fun f : Y → ℂ => f * a) '' S, hs.image _, ?_, ?_⟩
  · rintro _ ⟨f, h, rfl⟩
    exact (hf f h).mul ha
  · intro n hn d
    rw [AddMonoidAlgebra.coeff_mul_single_apply]
    obtain ⟨f, h, he⟩ := hv n hn (d + -p n)
    exact ⟨_, ⟨f, h, rfl⟩, congrArg (· * a (u n)) he⟩

theorem Menu.mul_sparse (hA : Menu C u A) (hP : Sparse C u P) :
    Menu C u (fun n => A n * P n) := by
  obtain ⟨s, a, p, ha, hp⟩ := hP
  refine (Menu.sum s (fun g n => A n * AddMonoidAlgebra.single (p n g) (a g (u n)))
    (fun g _ => hA.mul_single (fun n => p n g) (ha g))).congr ?_
  intro n hn
  rw [hp n hn, Finset.mul_sum]

theorem Menu.sparse_mul (hA : Menu C u A) (hP : Sparse C u P) :
    Menu C u (fun n => P n * A n) :=
  (hA.mul_sparse hP).congr fun _ _ => mul_comm _ _

end

theorem Sparse.const (P : Laurent G) : Sparse C u (fun _ => P) := by
  refine ⟨P.coeff.support, fun g _ => P.coeff g, fun _ => id,
    fun _ => continuous_const, fun _ _ => ?_⟩
  exact (AddMonoidAlgebra.sum_coeff_single P).symm

/-- A linear monomial substitution shifts the exponents but multiplies
each individual term by no scalar. Injectivity is not needed here. -/
theorem Sparse.mapDomain (s : Finset G) (p : ℕ → G → G)
    (hP : ∀ n ∈ C, (P n).coeff.support ⊆ s)
    (a : G → Y → ℂ) (ha : ∀ g, Continuous (a g))
    (he : ∀ n ∈ C, ∀ g, a g (u n) = (P n).coeff g) :
    Sparse C u (fun n => AddMonoidAlgebra.mapDomain (p n) (P n)) := by
  refine ⟨s, a, p, ha, fun n hn => ?_⟩
  simp_rw [he n hn]
  calc
    AddMonoidAlgebra.mapDomain (p n) (P n) =
        AddMonoidAlgebra.mapDomain (p n) ((P n).coeff.sum AddMonoidAlgebra.single) := by
      rw [AddMonoidAlgebra.sum_coeff_single]
    _ = ∑ g ∈ (P n).coeff.support, AddMonoidAlgebra.single (p n g) ((P n).coeff g) := by
      rw [AddMonoidAlgebra.mapDomain_sum]
      simp only [AddMonoidAlgebra.mapDomain_single, Finsupp.sum]
    _ = _ := Finset.sum_subset (hP n hn) fun g _ h => by
      rw [Finsupp.notMem_support_iff.mp h, AddMonoidAlgebra.single_zero]

variable {ι κ τ : Type*}

/-- A polynomial menu for each entry, possibly different between entries. -/
def MatrixMenu (C : Set ℕ) (u : ℕ → Y) (M : ℕ → Matrix ι κ (Laurent G)) : Prop :=
  ∀ i j, Menu C u (fun n => M n i j)

def MatrixSparse (C : Set ℕ) (u : ℕ → Y) (M : ℕ → Matrix ι κ (Laurent G)) : Prop :=
  ∀ i j, Sparse C u (fun n => M n i j)

theorem MatrixSparse.const (M : Matrix ι κ (Laurent G)) :
    MatrixSparse C u (fun _ => M) := fun i j => Sparse.const (M i j)

theorem MatrixMenu.uniform [Finite ι] [Finite κ] {M : ℕ → Matrix ι κ (Laurent G)}
    (h : MatrixMenu C u M) :
    ∃ S : Set (Y → ℂ), S.Finite ∧ (∀ f ∈ S, Continuous f) ∧
      ∀ n ∈ C, ∀ i j d, ∃ f ∈ S, f (u n) = (M n i j).coeff d := by
  unfold MatrixMenu Menu at h
  choose S hS hcont hval using h
  refine ⟨⋃ i, ⋃ j, S i j, finite_iUnion (fun i => finite_iUnion (hS i)), ?_, ?_⟩
  · intro f hf
    obtain ⟨i, j, hij⟩ := mem_iUnion₂.mp hf
    exact hcont i j f hij
  · intro n hn i j d
    obtain ⟨f, hf, he⟩ := hval i j n hn d
    exact ⟨f, mem_iUnion₂.mpr ⟨i, j, hf⟩, he⟩

variable [AddCommGroup G]

theorem MatrixMenu.left [Fintype κ] {M : ℕ → Matrix κ τ (Laurent G)}
    {P : ℕ → Matrix ι κ (Laurent G)} (hM : MatrixMenu C u M) (hP : MatrixSparse C u P) :
    MatrixMenu C u (fun n => P n * M n) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Menu.sum Finset.univ (fun k n => P n i k * M n k j)
    (fun k _ => (hM k j).sparse_mul (hP i k))

theorem MatrixMenu.right [Fintype κ] {M : ℕ → Matrix ι κ (Laurent G)}
    {P : ℕ → Matrix κ τ (Laurent G)} (hM : MatrixMenu C u M) (hP : MatrixSparse C u P) :
    MatrixMenu C u (fun n => M n * P n) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Menu.sum Finset.univ (fun k n => M n i k * P n k j)
    (fun k _ => (hM i k).mul_sparse (hP k j))

theorem MatrixMenu.scale {M : ℕ → Matrix ι κ (Laurent G)}
    {q : ℕ → Laurent G} (hM : MatrixMenu C u M) (hq : Sparse C u q) :
    MatrixMenu C u (fun n => q n • M n) := by
  intro i j
  exact (hM i j).sparse_mul hq

end IET.Coefficient
end
