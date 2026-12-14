module

public import NilBohr.AlweissOrbit

/-!
# Passing from a dimension bound to graph coordinates

We take pivot indices by extending the empty independent family in the
quotient. The free indices are their complement. Only the number of pivots,
and not the size of any matrix coefficient, enters the proof.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

open Finset TopologicalSpace

/-- A real vector subspace of codimension at most `C` contains a graph
with at least `N - C` free coordinates. -/
theorem graph_in_subspace {N C : ℕ} (V : Submodule ℝ (Fin N → ℝ))
    (hV : Module.finrank ℝ ((Fin N → ℝ) ⧸ V) ≤ C) :
    ∃ G : Graph C, G.free ⊆ range N ∧ N ≤ G.free.card + C ∧
      ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → (fun i : Fin N => G.point x i) ∈ V := by
  classical
  let e : Fin N → Fin N → ℝ := fun i => Pi.single i 1
  let v := fun i => V.mkQ (e i)
  obtain ⟨I, _, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ v) (Set.empty_subset (Set.univ : Set (Fin N)))
  have hI : Fintype.card I ≤ C := (LinearIndependent.fintype_card_le_finrank hli).trans hV
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin C) by simpa using hI)
  let dep := Function.extend ι (fun i : I => i.val.val) (fun _ => 0)
  have hdep (i : I) : dep (ι i) = i.val.val := ι.injective.extend_apply _ _ i
  have hex (i : Fin N) : ∃ c : I → ℝ, ∑ j : I, c j • v j = v i := by
    have h : v i ∈ Submodule.span ℝ (v '' I) := hspan ⟨i, Set.mem_univ _, rfl⟩
    rw [Set.image_eq_range] at h
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  choose c hc using hex
  let w := fun i : Fin N => ∑ j : I, c i j • e j
  have hw (i : Fin N) : e i - w i ∈ V := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
    unfold w
    rw [map_sum]
    simp only [map_smul]
    exact (hc i).symm
  let A (i j : ℕ) := if hi : i < N then
      if hj : j < N then - w ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hA (i j : Fin N) : A i j = - w i j := by simp [A]
  have hzero (i j : ℕ) (hj : j ∉ univ.image dep) : A i j = 0 := by
    by_cases hi : i < N
    · by_cases h : j < N
      · rw [hA ⟨i, hi⟩ ⟨j, h⟩]
        unfold w
        rw [Finset.sum_apply, neg_eq_zero]
        apply sum_eq_zero
        intro b _
        have hb : (⟨j,h⟩ : Fin N) ≠ b.val := by
          intro he
          exact hj (mem_image.mpr ⟨ι b, mem_univ _, (hdep b).trans (congrArg Fin.val he.symm)⟩)
        simp [e, hb]
      · simp [A, hi, h]
    · simp [A, hi]
  let K := I.toFinsetᶜ
  let G : Graph C := ⟨K.image Fin.val, dep, A, hzero⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt
  · change N ≤ (K.image Fin.val).card + C
    rw [card_image_of_injective _ Fin.val_injective]
    unfold K
    rw [card_compl, Fintype.card_fin, Set.toFinset_card]
    omega
  intro x hx
  have hsum : (fun i : Fin N => G.point x i) =
      ∑ j ∈ K, x j • (e j - w j) := by
    ext i
    have he : ∑ j ∈ K, x j * e j i = x i := by
      simp only [e, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq]
      split
      · rfl
      · rename_i hi
        apply Eq.symm
        apply hx
        intro hm
        obtain ⟨b, hb, heq⟩ := mem_image.mp hm
        exact hi (Fin.val_injective heq ▸ hb)
    change x i + ∑ j ∈ K.image Fin.val, x j * A j i = _
    rw [sum_image Fin.val_injective.injOn, Finset.sum_apply]
    simp only [hA, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, mul_neg,
      sum_sub_distrib, sum_neg_distrib, he]
    rw [sub_eq_add_neg]
  rw [hsum]
  exact V.sum_mem fun i _ => V.smul_mem _ (hw i)

/-- Dimension bound for a closed subgroup whose quotient rotation occurs
as a factor of a nilrotation of dimension at most `D`. The map is not
required to be surjective. The allowance of `s.len` old coordinates
accounts for any relations among the frequencies already chosen. -/
def RankInput : Prop :=
  ∀ D : ℕ, ∀ s t : Prefix, s.Extends t → IndependentTail s t →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      (T : X ≃ₜ X), IsNilDim D X T → ForwardMinimal T →
    ∀ H : AddSubgroup (Torus t.len), IsClosed (H : Set (Torus t.len)) →
    ∀ π : X → Torus t.len ⧸ H, Continuous π →
      (∀ y, π (T y) = π y + (torusPoint t.len t.freq : Torus t.len ⧸ H)) →
      ∃ V : Submodule ℝ (Fin t.len → ℝ),
        Module.finrank ℝ ((Fin t.len → ℝ) ⧸ V) ≤ D + s.len ∧
        ∀ v ∈ V, (fun i => (v i : UnitAddCircle)) ∈ H

theorem graphRank_of_rank (h : RankInput) : GraphRankInput := by
  intro D s
  refine ⟨D + s.len, ?_⟩
  intro t hst hind X τ hc hm hn T hT hmin H hH π hπ hfactor
  obtain ⟨V, hV, hsub⟩ := h D s t hst hind X T hT hmin H hH π hπ hfactor
  obtain ⟨G, hfree, hcard, hg⟩ := graph_in_subspace V hV
  exact ⟨G, hfree, hcard, fun x hx => hsub _ (hg x hx)⟩

theorem seed_of_rank (horbit : BoundedOrbitInput) (hrank : RankInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  seed_of_orbits horbit (graphRank_of_rank hrank)

end NilBohr.Alweiss
