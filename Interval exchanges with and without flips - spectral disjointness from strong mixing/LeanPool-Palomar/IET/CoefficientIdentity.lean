module

public import IET.CoefficientMenu

/-! # Obstruction to a cleared intertwining identity -/

@[expose] public section
noncomputable section
open Set Filter

namespace IET.Coefficient

variable {Y G a b m r : Type*} [TopologicalSpace Y] [AddCommGroup G]
  {C : Set ℕ} {u : ℕ → Y}

theorem Revisits.positive {C : Set ℕ} {u : ℕ → Y} (hr : Revisits C u) :
    Revisits {n | n ∈ C ∧ 0 < n} u := by
  intro k hk s hs
  exact ((hr k hk.1 s hs).and_eventually (eventually_gt_atTop 0)).mono
    fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩

theorem MatrixMenu.obstruction [Finite m] [Finite r]
    {L R : ℕ → Matrix m r (Laurent G)} (hL : MatrixMenu C u L) (hR : MatrixMenu C u R)
    (hr : Revisits C u) (hC : C.Nonempty) {c : ℕ → ℂ} (hc : Escapes c)
    {p : ℕ → G}
    (he : ∀ n ∈ C, L n ≠ 0 ∧ L n = AddMonoidAlgebra.single (p n) (c n) • R n) : False := by
  obtain ⟨S, hs, hcont, hsval⟩ := hL.uniform
  obtain ⟨U, hu, hcont', huval⟩ := hR.uniform
  let ι := ↥(S ∪ U)
  have : Finite ι := (hs.union hu).to_subtype
  let F (i : ι) := i.val
  have hF (i : ι) : Continuous (F i) :=
    i.property.elim (hcont _) (hcont' _)
  refine hr.obstruction hC hF hc (Eventually.of_forall fun n hn => ?_)
  obtain ⟨hne, heq⟩ := he n hn
  have hex : ∃ i j g, (L n i j).coeff g ≠ 0 := by
    by_contra! hz
    apply hne
    exact Matrix.ext fun i j => AddMonoidAlgebra.ext (Finsupp.ext fun g => hz i j g)
  obtain ⟨i, j, g, hne'⟩ := hex
  obtain ⟨f, hf, hfv⟩ := hsval n hn i j g
  obtain ⟨f', hf', hfv'⟩ := huval n hn i j (-p n + g)
  refine ⟨⟨f, Or.inl hf⟩, ⟨f', Or.inr hf'⟩, hfv.trans_ne hne', ?_⟩
  change f (u n) = c n * f' (u n)
  rw [hfv, hfv', heq, Matrix.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_single_mul_apply]

variable [Fintype a] [Fintype b]

/-- After clearing the two endpoint denominators, the quotient transport
identity is an equality of nonzero Laurent matrices up to a scalar times a
monomial. Substituted target factors are already in the source variable. -/
def Cleared (A : Matrix a a (Laurent G)) (B : Matrix b b (Laurent G))
    (q : Laurent G) (P : Matrix a b (Laurent G)) (R : Matrix b r (Laurent G))
    (q' : Laurent G) (P' : Matrix a b (Laurent G)) (D' : Matrix m a (Laurent G))
    (c : ℂ) (p : G) : Prop :=
  let L := q' • (((D' * A) * P) * R)
  let N := q • ((D' * (P' * B)) * R)
  L ≠ 0 ∧ L = AddMonoidAlgebra.single p c • N

/-- Pathwise form of the finite-coefficient obstruction. The source factors
need no regularity; their coefficients may depend on the chosen source.
Only the target factors need continuous descriptions on the visited stratum. -/
theorem no_cleared [Finite m] [Finite r]
    (hr : Revisits C u) (hC : C.Nonempty)
    {A : ℕ → Matrix a a (Laurent G)} {B : ℕ → Matrix b b (Laurent G)}
    {q : Laurent G} {P : Matrix a b (Laurent G)} {R : Matrix b r (Laurent G)}
    {q' : ℕ → Laurent G} {P' : ℕ → Matrix a b (Laurent G)} {D' : ℕ → Matrix m a (Laurent G)}
    {c : ℕ → ℂ} {p : ℕ → G}
    (hA : MatrixMenu C u A) (hB : MatrixMenu C u B)
    (hq : Sparse C u q') (hP : MatrixSparse C u P') (hD : MatrixSparse C u D')
    (hc : Escapes c)
    (he : ∀ n ∈ C, Cleared (A n) (B n) q P R (q' n) (P' n) (D' n) (c n) (p n)) : False :=
  ((((hA.left hD).right (.const P)).right (.const R)).scale hq).obstruction
    ((((hB.left hP).left hD).right (.const R)).scale (.const q)) hr hC hc (p := p) he

end IET.Coefficient
end
