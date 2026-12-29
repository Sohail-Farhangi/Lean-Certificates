module

public import RankOne.Tower
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Why the towers generate

Two points of a level agree on larger and larger windows of coordinates.
Consequently, two disjoint compact sets eventually cannot meet the same
level. Approximate a set and its complement from inside by compact sets,
then select all levels meeting the first compact set.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Recipe

variable (R : Recipe)

/-- Every copy has at least one unused level on *each* side. Hence
the levels eventually decide the bits in any fixed finite window. -/
lemma window {n : ℕ} {i : Fin (R.h n)} {x y : X}
    (hx : x ∈ R.floorSet n i) (hy : y ∈ R.floorSet n i)
    {s : ℕ} (hs : s ≤ n) :
    ∀ k : ℤ, (s:ℤ)-n ≤ k → k < (R.h s:ℤ) + (n-s : ℤ) →
      (x ∈ R.level s k ↔ y ∈ R.level s k) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    intro k lo hi
    let j : Fin (R.h n) := ⟨k.toNat,by omega⟩
    have e : (j.val:ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [← e]
    change x ∈ R.floorSet n j ↔ y ∈ R.floorSet n j
    constructor
    · intro h; rwa [R.level_unique h hx]
    · intro h; rwa [R.level_unique h hy]
  | of_succ s hs ih =>
    intro k lo hi
    rw [level_copies,R.level_copies s k y]
    apply exists_congr
    intro j
    have := R.bottom s j
    have := R.pad s j
    exact ih _ (by omega) (by omega)

lemma bits {n : ℕ} {i : Fin (R.h n)} {x y : X}
    (hx : x ∈ R.floorSet n i) (hy : y ∈ R.floorSet n i)
    (k : ℤ) (s : ℕ) (h : s + k.natAbs ≤ n) : x k s = y k s := by
  have hv : x ∈ R.valid := hx.2
  have hw : y ∈ R.valid := hy.2
  have := R.hpos s
  have e := R.window hx hy (s:=s) (by omega) (-k) (by omega) (by omega)
  apply Bool.eq_iff_iff.mpr
  simpa [level,mark,hv,hw] using e

/-- Two disjoint compact sets eventually never meet the same level. -/
theorem distinguish {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hd : Disjoint A B) :
    ∀ᶠ n in atTop, ∀ i, ∀ x ∈ A, ∀ y ∈ B,
      x ∈ R.floorSet n i → y ∉ R.floorSet n i := by
  by_contra h
  have bad : ∀ r : ℕ, ∃ n, r ≤ n ∧ ∃ i : Fin (R.h n), ∃ x ∈ A, ∃ y ∈ B,
      x ∈ R.floorSet n i ∧ y ∈ R.floorSet n i := by
    intro r
    obtain ⟨n,hn,he⟩ := frequently_atTop.mp (not_eventually.mp h) r
    push Not at he
    exact ⟨n,hn,he⟩
  choose n hn i x hx y hy ex ey using bad
  obtain ⟨p,hp,φ,hφ,ht⟩ := (hA.prod hB).tendsto_subseq
    (x:=fun r ↦ (x r,y r)) (fun r ↦ ⟨hx r,hy r⟩)
  apply Set.disjoint_iff_forall_ne.mp hd hp.1 hp.2
  funext k s
  have hc : Continuous (fun z : X ↦ z k s) := (continuous_apply s).comp (continuous_apply k)
  apply tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp ht.fst_nhds)
    ((hc.tendsto _).comp ht.snd_nhds)
  filter_upwards [eventually_ge_atTop (s + k.natAbs)] with r hr
  exact R.bits (ex (φ r)) (ey (φ r)) k s (hr.trans ((hφ.id_le r).trans (hn (φ r))))

open Classical in
/-- Select the levels that visit a given set. -/
def visiting (n : ℕ) (A : Set X) : Finset (Fin (R.h n)) :=
  Finset.univ.filter fun i ↦ (A ∩ R.floorSet n i).Nonempty

def selected (n : ℕ) (J : Finset (Fin (R.h n))) : Set X :=
  ⋃ i ∈ J, R.floorSet n i

lemma selected_meas (n : ℕ) (J : Finset (Fin (R.h n))) :
    MeasurableSet (R.selected n J) :=
  MeasurableSet.biUnion J.countable_toSet fun _ _ ↦ R.level_meas _ _

open scoped symmDiff

lemma sandwich {A B D : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (ha : A ⊆ D) (hb : B ⊆ Dᶜ) :
    ∀ᶠ n in atTop, D ∆ R.selected n (R.visiting n A) ⊆
      (D \ A) ∪ (Dᶜ \ B) ∪ (R.tower n)ᶜ := by
  classical
  filter_upwards [R.distinguish hA hB (Set.disjoint_left.mpr fun x hx hy ↦ hb hy (ha hx))]
    with n hn
  intro x hx
  rcases mem_symmDiff.mp hx with ⟨h,h'⟩ | ⟨h,h'⟩
  · by_cases hA' : x ∈ A
    · right
      intro ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      apply h'
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hA',hi⟩,hi⟩
    · exact Or.inl (Or.inl ⟨h,hA'⟩)
  · left; right
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp h
    obtain ⟨_,y,hy,hy'⟩ := Finset.mem_filter.mp hi
    exact ⟨h',fun hx' ↦ hn i y hy x hx' hy' hx⟩

namespace Realization
variable {R : Recipe} (S : R.Realization)

lemma inner_approx {D : Set X} (h : MeasurableSet D) {ε : ℝ} (he : 0 < ε) :
    ∃ A, A ⊆ D ∧ IsCompact A ∧ S.μ.real (D \ A) < ε := by
  obtain ⟨A,ha,hc,hs⟩ := h.exists_isCompact_sdiff_lt (measure_ne_top S.μ _)
    (ENNReal.ofReal_ne_zero_iff.mpr he)
  refine ⟨A,ha,hc,?_⟩
  simpa [measureReal_def,ENNReal.toReal_ofReal he.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hs

theorem approximate {D : Set X} (h : MeasurableSet D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ J, S.μ.real (D ∆ R.selected n J) < ε := by
  obtain ⟨A,ha,hA,ea⟩ := S.inner_approx h (show 0 < ε/3 by linarith)
  obtain ⟨B,hb,hB,eb⟩ := S.inner_approx h.compl (show 0 < ε/3 by linarith)
  filter_upwards [R.sandwich hA hB ha hb,rate_zero.eventually
    (gt_mem_nhds (show 0 < ε/3 by linarith))] with n hn hr
  refine ⟨R.visiting n A,(measureReal_mono hn).trans_lt ?_⟩
  apply lt_of_le_of_lt (measureReal_union_le _ _)
  have hu := measureReal_union_le (μ:=S.μ) (D \ A) (Dᶜ \ B)
  linarith [S.uncovered n]

end Realization
end Recipe
end RankOne
