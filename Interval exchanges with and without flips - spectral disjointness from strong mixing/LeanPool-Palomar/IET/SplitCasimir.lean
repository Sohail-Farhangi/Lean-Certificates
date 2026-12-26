module

public import IET.SplitReductive

/-! # Casimir operators for concrete Lie algebras

The trace form of a matrix Lie algebra with zero solvable radical is
nondegenerate. A dual pair of bases constructs a commuting endomorphism
with trace the dimension of the Lie algebra, landing in the span of its
images. This is the ingredient of complete reducibility needed for an
affine section.
-/

@[expose] public section
noncomputable section
namespace IET.Split

open Module LinearMap LieAlgebra LieIdeal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] (L : LieSubalgebra K (End K E)) [HasTrivialRadical K L]

theorem trace_nondegenerate : (LieModule.traceForm K L E).Nondegenerate := by
  let I := InvariantForm.orthogonal (LieModule.traceForm K L E)
    (LieModule.traceForm_lieInvariant K L E) (⊤ : LieIdeal K L)
  have hI : LieModule.traceForm K I E = 0 := by
    ext ⟨x,hx⟩ ⟨y,hy⟩
    exact hy x (LieSubmodule.mem_top x)
  have hn := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero hI
  let D := ⁅I,I⁆
  have hD : LieRing.IsNilpotent D := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    rintro ⟨x,hx⟩
    apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (D : LieSubalgebra K L) (x := ⟨x,hx⟩)
    apply LieAlgebra.isNilpotent_ad_of_isNilpotent
    refine (LieModule.isNilpotent_iff_forall' (R := K)).mp hn
      ⟨⟨x, LieSubmodule.lie_le_left I I hx⟩, ?_⟩
    rwa [derivedSeries_eq_derivedSeriesOfIdeal_comap, LieIdeal.mem_comap]
  have hs : LieAlgebra.IsSolvable I := by
    obtain ⟨k,hk⟩ := LieAlgebra.IsSolvable.solvable K D
    rw [derivedSeries_eq_bot_iff] at hk
    refine LieAlgebra.IsSolvable.mk (k := k + 1) ((derivedSeries_eq_bot_iff I (k + 1)).mpr ?_)
    rwa [derivedSeriesOfIdeal_add, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  have hbot := HasTrivialRadical.eq_bot_of_isSolvable I
  have hzero : ∀ x, (∀ y, LieModule.traceForm K L E y x = 0) → x = 0 := by
    intro x hx
    have hm : x ∈ I := fun y _ => hx y
    rwa [hbot,LieSubmodule.mem_bot] at hm
  exact ⟨fun x hx => hzero x (fun y => (LieModule.traceForm_comm K L E y x).trans (hx y)),
    hzero⟩

/-- The Casimir commutes with the action, has controlled trace, and is a
sum of products of Lie generators. -/
theorem casimir :
    ∃ C : End K E, trace K E C = (finrank K L : K) ∧
      (∀ z : L, Commute C z.val) ∧
      (∀ U : Submodule K E, (∀ x : L, ∀ v : E, x.val v ∈ U) → ∀ v, C v ∈ U) := by
  let F := LieModule.traceForm K L E
  let d := F.toDual (trace_nondegenerate L)
  let e := finBasis K L
  let f := fun i => d.symm (e.coord i)
  have hf (i) (x : L) : F (f i) x = e.coord i x :=
    DFunLike.congr_fun (d.apply_symm_apply (e.coord i)) x
  let C : End K E := ∑ i, (e i).val * (f i).val
  refine ⟨C,?_,?_,?_⟩
  · have htr (i) : trace K E ((e i).val * (f i).val) = 1 := by
      rw [trace_mul_comm]
      change F (f i) (e i) = 1
      rw [hf,Basis.coord_apply,Basis.repr_self]
      simp
    simp [C,map_sum,htr]
  · intro z
    have hdual (j) : ∑ i, e.coord j ⁅z,e i⁆ • f i = -⁅z,f j⁆ := by
      apply d.injective
      ext x
      change F _ x = F _ x
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        map_neg,LinearMap.neg_apply, hf,smul_eq_mul]
      rw [LieModule.traceForm_apply_lie_apply', neg_neg, hf]
      conv_rhs => rw [← e.sum_repr x]
      rw [lie_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [lie_smul,map_smul,smul_eq_mul,mul_comm,Basis.coord_apply]
    have hs (r : Fin (finrank K L) → L) : (∑ i, r i : L).val = ∑ i, (r i).val :=
      map_sum L.incl r _
    have he : ∑ i, (⁅z,e i⁆ : L).val * (f i).val =
        -(∑ j, (e j).val * (⁅z,f j⁆ : L).val) := by
      have exp (i) : (⁅z,e i⁆ : L).val * (f i).val =
          ∑ j, (e j).val * (e.coord j ⁅z,e i⁆ • f i).val := by
        conv_lhs => rw [← e.sum_repr ⁅z,e i⁆]
        rw [hs, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          change e.repr _ j • (e j).val * (f i).val = (e j).val * (e.coord j _ • (f i).val)
          rw [smul_mul_assoc,mul_smul_comm,Basis.coord_apply]
      simp_rw [exp]
      rw [Finset.sum_comm,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.mul_sum,← hs,hdual]
        exact mul_neg _ _
    have hz : ⁅z.val,C⁆ = 0 := by
      unfold C
      rw [lie_sum]
      have prod (i) : ⁅z.val,(e i).val * (f i).val⁆ =
          (⁅z,e i⁆ : L).val * (f i).val + (e i).val * (⁅z,f i⁆ : L).val := by
        simp only [LieSubalgebra.coe_bracket, Ring.lie_def, sub_mul, mul_sub, mul_assoc,
          sub_add_sub_cancel]
      simp_rw [prod]
      rw [Finset.sum_add_distrib, he, neg_add_cancel]
    exact (sub_eq_zero.mp hz).symm
  · intro U hU v
    unfold C
    rw [LinearMap.sum_apply]
    exact U.sum_mem fun i _ => hU (e i) ((f i).val v)

end IET.Split
end
