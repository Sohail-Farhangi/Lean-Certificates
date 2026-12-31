module

public import PMix.RauzyReturn
public import PMix.ReversalPaths

/-!
# The complete two-storey partition for one Rauzy step (§2)

The base pieces and the single extra level partition the entire old
interval, not merely a conull subset. The matrix of counts of visits
before return is exactly the elementary transvection, with old labels as
row indices and induced labels as column indices.
-/

@[expose] public section
noncomputable section

open Set

namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] [Fintype α] {p q : Rows α} {e : Arrow α}
  {x y : α → ℝ} {t : ℝ} {i : α} {k : ℕ}

def level (p q : Rows α) (x y : α → ℝ) (i : α) (k : ℕ) : Set ℝ :=
  (p.iet x)^[k] '' piece q.top y i

@[simp] theorem level_zero (p q : Rows α) (x y : α → ℝ) (i : α) :
    level p q x y i 0 = piece q.top y i := by simp [level]

theorem Step.level_one (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y) :
    level p q x y e.loser 1 = Ico (∑ j, y j) (∑ j, x j) := by
  have he := (h.cuts hp hw).length
  have hz := hw.2.2.2 _ h.1.symm
  rw [level, Function.iterate_one]
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    have ht := h.loser_pass hp hw hu
    have hm := hp.iet_mem hw.1 ht.1
    exact ⟨le_of_not_gt (fun hlt ↦ ht.2.1 ⟨hm.1,hlt⟩),hm.2⟩
  · intro ht
    have hu : t - (∑ j, y j) ∈ Ico 0 (y e.loser) := by
      rw [hz,mem_Ico]
      exact ⟨sub_nonneg.mpr ht.1, by linarith only [ht.2, he]⟩
    refine ⟨_,piece_offset q.top y e.loser hu,?_⟩
    rw [(h.loser_offset hp hw hu).2.1]
    ring

theorem Step.level_cases (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hk : k < e.height i) (ht : t ∈ level p q x y i k) :
    (k = 0 ∧ t ∈ piece q.top y i) ∨
    (k = 1 ∧ i = e.loser ∧ t ∈ Ico (∑ j, y j) (∑ j, x j)) := by
  by_cases hk₀ : k = 0
  · exact Or.inl ⟨hk₀,by simpa only [hk₀,level_zero] using ht⟩
  have hi : i = e.loser := by
    by_contra hn
    rw [Arrow.height,ite_eq_right hn] at hk
    omega
  rw [Arrow.height,ite_eq_left hi] at hk
  have hk₁ : k = 1 := by omega
  exact Or.inr ⟨hk₁,hi,by simpa only [hk₁,hi,h.level_one hp hw] using ht⟩

/-- Every old point has a unique new column and floor, including endpoints. -/
theorem Step.tiling (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (t : ℝ) :
    t ∈ base x ↔ ∃! a : α × ℕ, a.2 < e.height a.1 ∧ t ∈ level p q x y a.1 a.2 := by
  have hq := h.valid hp
  have hy := (h.width_iff.mp hw).1
  have he := (h.cuts hp hw).length
  have hs := piece_subset_base hq.1 (fun j ↦ (hq.2.2 j).1) hy
  constructor
  · intro ht
    rcases lt_or_ge t (∑ j, y j) with hb|hb
    · obtain ⟨i,hi⟩ := hq.top_cover (x := y) ⟨ht.1,hb⟩
      refine ⟨(i,0),⟨by simp [Arrow.height]; split <;> decide,by simpa using hi⟩,?_⟩
      rintro ⟨j,k⟩ ⟨hk,hjk⟩
      rcases h.level_cases hp hw hk hjk with ⟨h₀,hj⟩|⟨_,_,h'⟩
      · exact Prod.ext (piece_unique hy hj hi (hq.2.2 j).1 (hq.2.2 i).1) h₀
      · exact (hb.not_ge h'.1).elim
    · refine ⟨(e.loser,1),⟨by simp [Arrow.height],?_⟩,?_⟩
      · exact (h.level_one hp hw).symm ▸ (show t ∈ Ico (∑ j,y j) (∑ j,x j) from ⟨hb,ht.2⟩)
      · rintro ⟨j,k⟩ ⟨hk,hjk⟩
        rcases h.level_cases hp hw hk hjk with ⟨_,hj⟩|⟨h₁,hj,_⟩
        · exact ((hs j hj).2.not_ge hb).elim
        · exact Prod.ext hj h₁
  · rintro ⟨⟨i,k⟩,⟨hk,hik⟩,_⟩
    rcases h.level_cases hp hw hk hik with ⟨_,hi⟩|⟨_,_,hi⟩
    · have hm := hs i hi
      exact ⟨hm.1,hm.2.trans_le (by rw [he]; exact le_add_of_nonneg_right (hw.1 _).le)⟩
    · exact ⟨(Finset.sum_nonneg fun j _ ↦ (hy j).le).trans hi.1,hi.2⟩

omit [Fintype α] in
theorem Arrow.label_count (e : Arrow α) (i j : α) :
    (∑ k ∈ Finset.range (e.height i), if e.label i k = j then (1 : ℤ) else 0) =
      e.matrix ℤ j i := by
  by_cases hi : i = e.loser
  · subst i
    rw [Arrow.height, ite_eq_left rfl, show (2 : ℕ) = 1 + 1 from rfl,
      Finset.sum_range_succ, Finset.sum_range_one]
    cases hs : e.side <;>
      simp [Arrow.label,Arrow.entry,Arrow.exit,hs,
        Arrow.matrix,Matrix.transvection,Matrix.one_apply,Matrix.single_apply,eq_comm,add_comm]
  · simp [Arrow.height,Arrow.label,hi,Ne.symm hi,Arrow.matrix,Matrix.transvection,
      Matrix.one_apply,eq_comm]

/-- The old-label visit counts along the actual orbit before first return. -/
theorem Step.visit_count (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (ht : t ∈ piece q.top y i) (j : α) :
    (∑ k ∈ Finset.range (e.height i),
      (piece p.top x j).indicator (fun _ ↦ (1 : ℤ)) ((p.iet x)^[k] t)) =
      e.matrix ℤ j i := by
  rw [← Arrow.label_count]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hm := (h.tower hp hw ht).2 k (Finset.mem_range.mp hk)
  by_cases he : e.label i k = j
  · rw [he] at hm
    rw [ite_eq_left he,indicator_of_mem hm]
  · rw [ite_eq_right he,indicator_of_notMem]
    exact fun hj ↦ he (piece_unique hw.1 hm hj (hp.2.2 _).1 (hp.2.2 _).1)

end PMix.Rauzy

namespace PMix.Reversal

open PMix.Rauzy

/-- In particular the unnormalized labelled map at reversal is precisely
the exchange in the statement, with no exceptional orbit discarded. -/
theorem reversal_iet (n : ℕ) (x : Fin (n+1) → ℝ) :
    (reversal n).iet x = exchange Fin.revPerm x := by
  have ht : (increasing n).Pairwise (· < ·) :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  refine (reversal_valid n).iet_eq_exchange _ _ ht (List.pairwise_reverse.mpr ?_)
  exact ht.imp (fun h ↦ Fin.rev_lt_rev.mpr h)

end PMix.Reversal
