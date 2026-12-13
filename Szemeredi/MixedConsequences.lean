module
public import Szemeredi.MixedDefs

/-! # Ordered finite unions and consequences of the mixed property -/
@[expose] public section
noncomputable section
open Set
namespace Szemeredi

/-- The finite unions lemma with literal sets of indices. The range is
zero-based. Only the nonempty subsets of this range are coloured. -/
theorem finite_unions_finset {m : ℕ} (hm : 0 < m) (k : ℕ)
    (c : ∀ A : Finset ℕ, A.Nonempty → A ⊆ Finset.range (U m k) → Fin m) :
    ∃ T : List (Finset ℕ), T.length = k ∧
      (∀ A ∈ T, A.Nonempty ∧ A ⊆ Finset.range (U m k)) ∧
      T.Pairwise (fun A B => ∀ x ∈ A, ∀ y ∈ B, x < y) ∧
      ∃ i, ∀ D : Finset (Finset ℕ), D ⊆ T.toFinset → D.Nonempty →
        ∃ (hn : (D.biUnion id).Nonempty) (hs : D.biUnion id ⊆ Finset.range (U m k)),
          c _ hn hs = i := by
  let extend (A : Finset ℕ) :=
    if h : A.Nonempty ∧ A ⊆ Finset.range (U m k) then c A h.1 h.2 else ⟨0,hm⟩
  obtain ⟨T,⟨hl,hs,hn⟩,i,hi⟩ := finite_unions m k fun t => extend t.toFinset
  have hblocks (A : Finset ℕ) (hA : A ∈ T.map List.toFinset) :
      A.Nonempty ∧ A ⊆ Finset.range (U m k) := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hA
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil t (hn t ht)
    refine ⟨⟨x,List.mem_toFinset.mpr hx⟩,fun y hy => Finset.mem_range.mpr (List.mem_range.mp ?_)⟩
    exact hs.subset (List.mem_flatten.mpr ⟨t,ht,List.mem_toFinset.mp hy⟩)
  refine ⟨T.map List.toFinset,by simp [hl],hblocks,?_,i,?_⟩
  · rw [List.pairwise_map]
    have h := (List.pairwise_flatten.mp (List.pairwise_lt_range.sublist hs)).2
    exact h.imp fun hh x hx y hy =>
      hh x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  intro D hd hd'
  let V := T.filter (fun t => decide (t.toFinset ∈ D))
  have hV (t : List ℕ) : t ∈ V ↔ t ∈ T ∧ t.toFinset ∈ D := by simp [V]
  have ht (A : Finset ℕ) (hA : A ∈ D) : ∃ t ∈ V, t.toFinset = A := by
    obtain ⟨t,hT,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hd hA))
    exact ⟨t,(hV _).mpr ⟨hT,hA⟩,rfl⟩
  obtain ⟨A,hA⟩ := hd'
  obtain ⟨x,hx⟩ := (hblocks _ (List.mem_toFinset.mp (hd hA))).1
  have hne : (D.biUnion id).Nonempty := ⟨x,Finset.mem_biUnion.mpr ⟨A,hA,hx⟩⟩
  have hsb : D.biUnion id ⊆ Finset.range (U m k) := by
    intro y hy
    obtain ⟨B,hB,hy'⟩ := Finset.mem_biUnion.mp hy
    exact (hblocks B (List.mem_toFinset.mp (hd hB))).2 hy'
  have he : V.flatten.toFinset = D.biUnion id := by
    ext y
    rw [List.mem_toFinset,List.mem_flatten,Finset.mem_biUnion]
    constructor
    · rintro ⟨t,ht,hy⟩
      exact ⟨t.toFinset,((hV t).mp ht).2,List.mem_toFinset.mpr hy⟩
    · rintro ⟨B,hB,hy⟩
      obtain ⟨t,hv,rfl⟩ := ht B hB
      exact ⟨t,hv,List.mem_toFinset.mp hy⟩
  obtain ⟨t,hv,_⟩ := ht A hA
  have hh := hi V List.filter_sublist (List.ne_nil_of_mem hv)
  refine ⟨hne,hsb,?_⟩
  simpa only [he,extend,dite_eq_left (And.intro hne hsb)] using hh

variable {G : Type*} [Group G] {N : Set G} {r q s : ℕ} {γ : ℝ}

theorem IPstar.one_mem (h : IPstar q N) : (1 : G) ∈ N := by
  obtain ⟨_,⟨t,ht,_,rfl⟩,hn⟩ := h (List.replicate q 1) (List.length_replicate ..)
  obtain ⟨n,_,rfl⟩ := List.sublist_replicate_iff.mp ht
  simpa using hn

theorem common_subset (F : Finset G) (hF : 1 ∈ F) : common N F ⊆ N := by
  intro g hg
  simpa using hg 1 hF

theorem one_mem_common (F : Finset G) : 1 ∈ common N F ↔ (↑F : Set G) ⊆ N := by
  constructor
  · exact fun h x hx => by simpa using h x hx
  · exact fun h x hx => by simpa using h hx

theorem IPstar.common_subset {F : Finset G} (h : IPstar q (common N F)) : (↑F : Set G) ⊆ N :=
  (one_mem_common F).mp h.one_mem

theorem Mixed.rank (hn : Mixed s r q γ N) (hs : 0 < s) : IPstar r N := by
  intro l hl
  obtain ⟨t,hb,ht,hF,_⟩ := hn l hl
  have hne : t ≠ [] := List.ne_nil_of_length_pos (ht.symm ▸ hs)
  have hm : t.prod ∈ FP t := ⟨t,.refl _,hne,rfl⟩
  exact ⟨_,hb.subset hm,hF (mem_fullFP.mpr (Or.inr hm))⟩

theorem Mixed.density [Countable G] (hn : Mixed s r q γ N) : γ ≤ dmp N := by
  obtain ⟨t,_,_,_,_,hd⟩ := hn (List.replicate r 1) (List.length_replicate ..)
  exact hd.trans (dmp_mono (common_subset (fullFP t) (mem_fullFP.mpr (Or.inl rfl))))

theorem common_single (N : Set G) (a : G) :
    common N (fullFP [a]) = N ∩ ((a * ·) ⁻¹' N) := by
  classical
  ext g
  simp [common,fullFP,List.sublists]

theorem Mixed.order_one (hn : Mixed 1 r q γ N) (l : List G) (hl : l.length = r) :
    ∃ a ∈ FP l, a ∈ N ∧ IPstar q (N ∩ ((a * ·) ⁻¹' N)) ∧
      γ ≤ dmp (N ∩ ((a * ·) ⁻¹' N)) := by
  obtain ⟨t,hb,ht,hN,hq,hd⟩ := hn l hl
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ht
  have hm : a ∈ FP [a] := ⟨[a],.refl _,by simp,by simp⟩
  rw [common_single] at hq hd
  exact ⟨_,hb.subset hm,hN (mem_fullFP.mpr (Or.inr hm)),hq,hd⟩

end Szemeredi
