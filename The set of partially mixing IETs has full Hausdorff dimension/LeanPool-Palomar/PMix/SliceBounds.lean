module

public import PMix.Slice

/-! # Compactness and interior bounds for positive cylinders -/
@[expose] public section
noncomputable section
open Matrix Set PMix.SectionMap
open scoped Matrix
namespace PMix.Rauzy

variable {k : ℕ} {x : Fin k → ℝ} {p q : Rows (Fin k)}
  {l : List (Arrow (Fin k))}

theorem simplex_closed (k : ℕ) : IsClosed (simplex k) :=
  isClosed_Ici.inter (isClosed_eq (f := fun x : Fin k → ℝ ↦ ∑ i, x i)
    (g := fun _ ↦ (1 : ℝ)) (by fun_prop) continuous_const)

theorem simplex_compact (k : ℕ) : IsCompact (simplex k) := by
  refine (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := 1)).of_isClosed_subset (simplex_closed k) ?_
  intro x hx
  exact ⟨hx.1,fun i ↦ (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans_eq hx.2⟩

theorem slice_closure (l : List (Arrow (Fin k))) : closure (slice l) ⊆ simplex k :=
  closure_minimal inter_subset_right (simplex_closed k)

theorem slice_compact (l : List (Arrow (Fin k))) : IsCompact (closure (slice l)) :=
  (simplex_compact k).of_isClosed_subset isClosed_closure (slice_closure l)

theorem Walk.slice_sigma (h : Walk p l q) : IsSigmaCompact (slice l) := by
  obtain ⟨V,hV,hcov⟩ := h.raw_open.isClosed_compl.isGδ.eq_iInter_nat
  refine ⟨fun n ↦ simplex k ∩ (V n)ᶜ,fun n ↦ (simplex_compact k).inter_right
    (hV n).isClosed_compl,?_⟩
  rw [← inter_iUnion,← compl_iInter,← hcov,compl_compl,Set.inter_comm]
  rfl

theorem pos_mul_simplex {M : Matrix (Fin k) (Fin k) ℝ} (hM : ∀ i j, 0 < M i j)
    (hx : x ∈ simplex k) (i : Fin k) : 0 < (M *ᵥ x) i := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < x j := by
    by_contra! hn
    have ht : ∑ i, x i ≤ 0 := Finset.sum_nonpos (fun j _ ↦ hn j)
    linarith only [hx.2,ht]
  exact Finset.sum_pos' (fun t _ ↦ mul_nonneg (hM i t).le (hx.1 t))
    ⟨j,Finset.mem_univ _,mul_pos (hM i j) hj⟩

variable [NeZero k]

theorem Walk.slice_nonempty (h : Walk p l q) : (slice l).Nonempty := by
  have hm := pos_normalized (x := (1 : Fin k → ℝ)) (fun _ ↦ zero_lt_one)
  have hu := h.slice_into (v := []) (normalized_to_simplex hm) ((raw_nil _).mpr hm.1)
  rw [List.append_nil] at hu
  exact ⟨_,hu⟩

theorem Walk.slice_volume (h : Walk p l q) : 0 < coneVolume k (slice l) :=
  coneVolume_pos h.raw_open rfl h.slice_nonempty fun _ hx ↦ (h.slice_normal hx).1

theorem Walk.slice_floor (h : Walk p l q) (hpos : ∀ i j, 0 < product ℝ l i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ slice l, ∀ j, δ ≤ x j := by
  let F := project (product ℝ l)
  have hs : slice l ⊆ F '' simplex k := by
    have he := h.slice_project (.nil _)
    rw [List.append_nil] at he
    exact he.ge.trans (image_mono inter_subset_right)
  have hc := (simplex_compact k).image_of_continuousOn h.project_cont
  have hn := h.slice_nonempty.mono hs
  have hh : ∀ i : Fin k, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ F '' simplex k, δ ≤ x i := by
    intro i
    obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn (continuous_apply i).continuousOn
    refine ⟨x i,?_,fun _ ht ↦ hmin ht⟩
    obtain ⟨z,hz,rfl⟩ := hx
    exact mul_pos (inv_pos.mpr (SectionMap.mass_pos h.positiveColumns.col hz))
      (pos_mul_simplex hpos hz i)
  choose δ hδ hh' using hh
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  exact ⟨δ i,hδ i,fun x hx j ↦ (hi j (Finset.mem_univ _)).trans (hh' j x (hs hx))⟩

end PMix.Rauzy
