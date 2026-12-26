module

public import IET.CoefficientIdentity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! # The measurable finite-coefficient obstruction

All Laurent coefficients are observed simultaneously on a countable lattice.
A source-dependent stratum fixes a finite set containing all endpoint supports.
Poincaré recurrence is applied before choosing the finite coefficient menus.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory

namespace IET.Coefficient

variable {X G ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {S : X → X} [Countable G]

/-- For almost every source, the positive visits to a suitable stratum
provide a recurrent sequence, and all target polynomials are sparse on it,
even after arbitrary monomial substitutions. -/
theorem sparse_recurrence [Finite ι] (hS : MeasurePreserving S μ μ)
    (P : X → ι → Laurent G) (hm : ∀ i g, Measurable (fun x => (P x i).coeff g)) :
    ∀ᵐ x ∂μ, ∃ (C : Set ℕ) (u : ℕ → ι → G → ℂ),
      C.Nonempty ∧ (∀ n ∈ C, 0 < n) ∧ Revisits C u ∧
      ∀ (p : ℕ → G → G) i, Sparse C u (fun n =>
        AddMonoidAlgebra.mapDomain (p n) (P (S^[n] x) i)) := by
  classical
  let a (x : X) (i : ι) (g : G) := (P x i).coeff g
  have ha : Measurable a := Measurable.of_eval fun i => Measurable.of_eval (hm i)
  let A (s : Finset G) := {x | ∀ i, (P x i).coeff.support ⊆ s}
  have hA (s : Finset G) : MeasurableSet (A s) := by
    have hchar : A s = ⋂ i : ι, ⋂ g ∈ (↑s : Set G)ᶜ, {x | a x i g = 0} := by
      ext x
      simp only [A, mem_ofPred_eq, mem_iInter, mem_compl_iff, Finset.mem_coe]
      constructor
      · intro h i g hg
        exact Finsupp.notMem_support_iff.mp fun hgi => hg (h i hgi)
      · intro h i g hg
        by_contra hn
        exact (Finsupp.mem_support_iff.mp hg) (h i g hn)
    rw [hchar]
    exact MeasurableSet.iInter fun i =>
      MeasurableSet.biInter (Set.to_countable _) fun g _ => (hm i g) (measurableSet_singleton 0)
  have hall : ∀ᵐ x ∂μ, ∀ s : Finset G,
      Revisits {n | S^[n] x ∈ A s} (fun n => a (S^[n] x)) :=
    ae_all_iff.mpr fun s => revisits_ae hS (hA s) ha
  filter_upwards [hall] with x hx
  let := Fintype.ofFinite ι
  let s := Finset.univ.biUnion fun i => (P (S x) i).coeff.support
  have hs : S x ∈ A s := fun i _ hg => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hg⟩
  refine ⟨{n | S^[n] x ∈ A s ∧ 0 < n}, fun n => a (S^[n] x), ⟨1, hs, by decide⟩,
    fun _ hn => hn.2, (hx s).positive, fun p i => ?_⟩
  exact Sparse.mapDomain s p (fun _ hn => hn.1 i)
    (fun g y => y i g) (fun g => (continuous_apply g).comp (continuous_apply i))
    (fun _ _ _ => rfl)

variable [AddCommGroup G] {a b m r : Type*} [Fintype a] [Fintype b] [Finite m] [Finite r]

/-- The cleared-matrix version of the coefficient obstruction in Section 7.
The long products have coefficients in one fixed finite alphabet, enlarged by
zero if necessary. The endpoint factors are otherwise arbitrary Laurent
matrices with measurable coefficients. The exponent substitution and the
monomial shift are unrestricted; no scalar phase is allowed in the substitution. -/
theorem finite_coefficient_obstruction (hS : MeasurePreserving S μ μ)
    {K : Set ℂ} (hK : K.Finite)
    (A : X → ℕ → Matrix a a (Laurent G)) (B : X → ℕ → Matrix b b (Laurent G))
    (q : X → Laurent G) (P : X → Matrix a b (Laurent G))
    (R : X → Matrix b r (Laurent G)) (D : X → Matrix m a (Laurent G))
    (hq : ∀ g, Measurable (fun x => (q x).coeff g))
    (hP : ∀ i j g, Measurable (fun x => (P x i j).coeff g))
    (hD : ∀ i j g, Measurable (fun x => (D x i j).coeff g))
    (hA : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → ∀ i j g, (A x n i j).coeff g ∈ K)
    (hB : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → ∀ i j g, (B x n i j).coeff g ∈ K) :
    ∀ᵐ x ∂μ, ∀ (p : ℕ → G) (σ : ℕ → G → G) (c : ℕ → ℂ), Escapes c →
      ¬ (∀ n : ℕ, 0 < n → Cleared (A x n) (B x n) (q x) (P x) (R x)
        (AddMonoidAlgebra.mapDomain (σ n) (q (S^[n] x)))
        ((P (S^[n] x)).map (AddMonoidAlgebra.mapDomain (σ n)))
        ((D (S^[n] x)).map (AddMonoidAlgebra.mapDomain (σ n)))
        (c n) (p n)) := by
  let L : X → (Unit ⊕ (a × b) ⊕ (m × a)) → Laurent G :=
    fun x => Sum.elim (fun _ => q x)
      (Sum.elim (fun ij => P x ij.1 ij.2) (fun ij => D x ij.1 ij.2))
  have hL : ∀ i g, Measurable (fun x => (L x i).coeff g) := by
    rintro (_ | (⟨i,j⟩ | ⟨i,j⟩)) g
    · exact hq g
    · exact hP i j g
    · exact hD i j g
  filter_upwards [sparse_recurrence hS L hL, hA, hB] with x hx ha hb
  intro p σ c hc he
  obtain ⟨C, u, hC, hpos, hr, hsp⟩ := hx
  have hMA : MatrixMenu C u (A x) :=
    fun i j => Menu.of_finite hK fun n hn => ha n (hpos n hn) i j
  have hMB : MatrixMenu C u (B x) :=
    fun i j => Menu.of_finite hK fun n hn => hb n (hpos n hn) i j
  exact no_cleared (q := q x) (P := P x) (R := R x) (p := p)
    (q' := fun n => AddMonoidAlgebra.mapDomain (σ n) (q (S^[n] x)))
    (P' := fun n => (P (S^[n] x)).map (AddMonoidAlgebra.mapDomain (σ n)))
    (D' := fun n => (D (S^[n] x)).map (AddMonoidAlgebra.mapDomain (σ n)))
    hr hC hMA hMB (hsp σ (.inl ()))
    (fun i j => hsp σ (.inr (.inl (i, j)))) (fun i j => hsp σ (.inr (.inr (i, j))))
    hc fun n hn => he n (hpos n hn)

end IET.Coefficient
end
