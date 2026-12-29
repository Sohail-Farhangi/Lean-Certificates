module

public import RankOne.Trial

/-!
# Keep the labels when joining the Fourier supports

A primitive frequency and its negative have the same label. Choose one
of them by a sign convention. Parseval now gives a factor of two, while
the label recovers the separate real polynomials from their common sum.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Complex UnitAddTorus
open scoped Topology ComplexConjugate
open OAI.AsymptoticallyMinimalLittlewood.Auxiliary

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Finset

def select {I : Type} (label : I → ℕ) (c : I → ℂ) (i : ℕ) (s : I) : ℂ :=
  if label s = i then c s else 0

namespace Half

lemma tagged_energy {n : ℕ} (f₀ : Tor n → ℝ) (hc : Continuous f₀) (c : (Fin n → ℤ) →₀ ℂ)
    (he : ∀ x, (f₀ x : ℂ) = ∑ s ∈ c.support, c s*mFourier s x) :
    (∑ s ∈ c.support, ‖c s‖^2) = sqMass f₀ := by
  classical
  let f : C((Fin n → UnitAddCircle),ℂ) := ⟨fun x ↦ (f₀ x : ℂ), by fun_prop⟩
  have hf : ∀ s, mFourierCoeff f s = c s := by
    intro s
    convert coeff_finite_sum c s using 1
    exact congrArg (fun g ↦ mFourierCoeff g s) (funext he)
  have hh := parseval_continuous f
  simp_rw [hf] at hh
  have he' : (∫ x, ‖f x‖^2) = sqMass f₀ := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [he'] at hh
  have hs : HasSum (fun s ↦ ‖c s‖^2) (∑ s ∈ c.support, ‖c s‖^2) :=
    hasSum_sum_of_ne_finset_zero (fun s hs ↦ by simp [Finsupp.notMem_support_iff.mp hs])
  exact hs.unique hh

lemma pairs {n : ℕ} (c : (Fin n → ℤ) →₀ ℂ)
    (S : Finset (Fin n → ℤ)) (hp : ∀ s ∈ S, positive n s)
    (hc : ∀ s, s ∈ c.support ↔ s ∈ S ∨ -s ∈ S)
    {E : Type} [AddCommMonoid E] (f : (Fin n → ℤ) → E) :
    ∑ s ∈ c.support, f s = ∑ s ∈ S, (f s+f (-s)) := by
  classical
  have hd : Disjoint S (S.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro s hs hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    exact positive_not_neg (hp t ht) (hp _ hs)
  have he : c.support = S ∪ S.image Neg.neg := by
    ext s
    simpa only [Finset.mem_union, Finset.mem_image, neg_eq_iff_eq_neg,
      exists_eq_right] using hc s
  rw [he, Finset.sum_union hd, Finset.sum_image (by
    intro x _ y _ h; exact neg_injective h), Finset.sum_add_distrib]

variable {n M : ℕ} {p : ℝ}

theorem single {f : Tor n → ℝ} (hf : Continuous f) {L : Freq n → ℕ} {i : ℕ}
    (hk : Tagged L i f) :
    ∃ (S : Finset (Freq n)) (a : Freq n → ℂ),
      (∀ s ∈ S, positive n s ∧ L s = i ∧ a s ≠ 0) ∧
      (∀ x, (f x : ℂ) = (∑ s ∈ S, a s*mFourier s x) + conj (∑ s ∈ S, a s*mFourier s x)) ∧
      2*∑ s ∈ S, ‖a s‖^2 = sqMass f := by
  classical
  obtain ⟨c,hs,he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hk
  have hp : ∀ s ∈ c.support, primitive n s ∧ L s = i :=
    fun s h ↦ ((Finsupp.mem_supported ℂ c).mp hs) h
  have hc (x) : (f x : ℂ) = ∑ s ∈ c.support, c s*mFourier s x := by
    have hh := congrFun he x
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, smul_eq_mul] using hh.symm
  have hconj (s) : c (-s) = conj (c s) := by
    have ha (t : Freq n) : mFourierCoeff (fun x ↦ (f x : ℂ)) t = c t := by
      convert coeff_finite_sum c t using 1
      exact congrArg (fun g ↦ mFourierCoeff g t) (funext hc)
    simpa only [ha] using coeff_real_neg f s
  let S := c.support.filter (positive n)
  have hS (s) (ht : s ∈ S) := (Finset.mem_filter.mp ht).2
  have hsneg (s) : -s ∈ c.support ↔ s ∈ c.support := by
    simp only [Finsupp.mem_support_iff, hconj, map_ne_zero]
  have hSp (s) : s ∈ c.support ↔ s ∈ S ∨ -s ∈ S := by
    simp only [S, Finset.mem_filter, hsneg, ← and_or_left]
    exact ⟨fun h ↦ ⟨h, primitive_positive_or_neg (hp s h).1⟩,fun h ↦ h.1⟩
  refine ⟨S,c,?_,?_,?_⟩
  · intro s h
    have h' := (mem_filter.mp h).1
    exact ⟨hS s h, (hp s h').2, Finsupp.mem_support_iff.mp h'⟩
  · intro x
    rw [hc, pairs c S hS hSp, Finset.sum_add_distrib]
    simp only [map_sum, map_mul, hconj, mFourier_neg]
  · rw [← tagged_energy f hf c hc, pairs c S hS hSp]
    simp only [hconj, norm_conj]
    rw [Finset.sum_add_distrib]
    ring

theorem data (D : Scheme p M) (hD : 0 < D.E) :
    ∃ (S : Finset (Freq D.n)) (c : Freq D.n → ℂ),
      S.Nonempty ∧ (∀ s ∈ S, positive D.n s) ∧ (∀ s ∈ S, c s ≠ 0) ∧
      (∀ i < M, ∀ x, (coeff p D.R i x : ℂ) =
        (∑ s ∈ S, select D.tag c i s*mFourier s x)
        + conj (∑ s ∈ S, select D.tag c i s*mFourier s x)) ∧
      (∀ s ∈ S, D.tag s < M) ∧ 2*∑ s ∈ S, ‖c s‖^2 = D.E := by
  classical
  have ht (i : ℕ) (hi : i < M) := single (D.cont_coeff i) (D.spec i hi)
  choose! S a hS hpoly hE using ht
  let U := (range M).biUnion S
  let c (s : Freq D.n) := a (D.tag s) s
  have hU (s : Freq D.n) (hs : s ∈ U) :
      D.tag s < M ∧ s ∈ S (D.tag s) ∧ positive D.n s ∧ c s ≠ 0 := by
    obtain ⟨i,hi,hsi⟩ := mem_biUnion.mp hs
    have h := hS i (mem_range.mp hi) s hsi
    unfold c
    rw [h.2.1]
    exact ⟨mem_range.mp hi,hsi,h.1,h.2.2⟩
  have hd : Set.PairwiseDisjoint (↑(range M)) S := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro s hs ht
    exact hij (((hS i (mem_range.mp hi) s hs).2.1.symm).trans (hS j (mem_range.mp hj) s ht).2.1)
  have hsum : 2*∑ s ∈ U, ‖c s‖^2 = D.E := by
    unfold U Scheme.E
    rw [sum_biUnion hd,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← hE i (mem_range.mp hi)]
    congr 1
    apply sum_congr rfl
    intro s hs
    simp only [c,(hS i (mem_range.mp hi) s hs).2.1]
  have hu : U.Nonempty := by
    by_contra! h
    rw [h,sum_empty,mul_zero] at hsum
    exact hD.ne hsum
  refine ⟨U,c,hu,fun s h ↦ (hU s h).2.2.1,fun s h ↦ (hU s h).2.2.2,?_,
    fun s h ↦ (hU s h).1,hsum⟩
  intro i hi x
  have heq : (∑ s ∈ U, select D.tag c i s*mFourier s x) =
      ∑ s ∈ S i, a i s*mFourier s x := by
    rw [← sum_subset (show S i ⊆ U from fun s hs ↦ mem_biUnion.mpr ⟨i,mem_range.mpr hi,hs⟩)
      (f := fun s ↦ select D.tag c i s*mFourier s x) (by
        intro s hu hsi
        have h : D.tag s ≠ i := by
          intro h
          exact hsi (h ▸ (hU s hu).2.1)
        simp [select,h])]
    apply sum_congr rfl
    intro s hs
    simp [select,c,(hS i hi s hs).2.1]
  rw [heq]
  exact hpoly i hi x

end Half
end RankOne
