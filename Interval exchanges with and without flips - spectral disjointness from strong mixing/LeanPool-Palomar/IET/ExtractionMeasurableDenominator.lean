module

public import IET.ExtractionMeasurableDependences
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # Finite lists of monomials for a common denominator over a subfield -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K E : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
    {J : Regular X K} {u v : X → E}

variable {ι : Type*}

def mon (Y : ι → E) (l : List ι) := (l.map Y).prod

def monMap (K : Type*) [Field K] [Algebra K E] (Y : ι → E) (s : Finset (List ι)) :=
  Fintype.linearCombination K (fun l : s => mon Y l.val)

theorem monMap_range (K : Type*) [Field K] [Algebra K E] (Y : ι → E) (s : Finset (List ι)) :
    LinearMap.range (monMap K Y s) = Submodule.span K (mon Y '' s) := by
  rw [monMap,Fintype.range_linearCombination,Set.image_eq_range]
  rfl

theorem monMap_mono (K : Type*) [Field K] [Algebra K E] (Y : ι → E)
    {s t : Finset (List ι)} (h : s ⊆ t) :
    LinearMap.range (monMap K Y s) ≤ LinearMap.range (monMap K Y t) := by
  rw [monMap_range,monMap_range]
  exact Submodule.span_mono (Set.image_mono h)

theorem monMap_mem (K : Type*) [Field K] [Algebra K E] (Y : ι → E) (s : Finset (List ι))
    (v : s → K) : monMap K Y s v ∈ IntermediateField.adjoin K (Set.range Y) := by
  let R := IntermediateField.adjoin K (Set.range Y)
  have h (l : List ι) : mon Y l ∈ R := by
    induction l with
    | nil => exact R.one_mem
    | cons i l ih => exact R.mul_mem (IntermediateField.subset_adjoin K _ (Set.mem_range_self i)) ih
  rw [monMap,Fintype.linearCombination_apply]
  exact R.toSubalgebra.toSubmodule.sum_mem fun i _ =>
    R.toSubalgebra.toSubmodule.smul_mem _ (h i)

theorem monMap_exists (K : Type*) [Field K] [Algebra K E] (Y : ι → E) {a : E}
    (ha : a ∈ Algebra.adjoin K (Set.range Y)) :
    ∃ s, a ∈ LinearMap.range (monMap K Y s) := by
  classical
  change a ∈ (Algebra.adjoin K (Set.range Y)).toSubmodule at ha
  rw [Algebra.adjoin_eq_span] at ha
  have h (b : E) (hb : b ∈ Submonoid.closure (Set.range Y)) : ∃ l, mon Y l = b := by
    induction hb using Submonoid.closure_induction with
    | mem b hb =>
      obtain ⟨i,rfl⟩ := hb
      exact ⟨[i],by simp [mon]⟩
    | one => exact ⟨[],rfl⟩
    | mul b c _ _ hb hc =>
      obtain ⟨l,rfl⟩ := hb
      obtain ⟨t,rfl⟩ := hc
      exact ⟨l ++ t, by simp [mon]⟩
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨l,rfl⟩ := h _ hb
    refine ⟨{l},?_⟩
    rw [monMap_range]
    exact Submodule.subset_span ⟨l,by simp,rfl⟩
  | zero => exact ⟨∅,Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    exact ⟨s ∪ t,Submodule.add_mem _ (monMap_mono K Y Finset.subset_union_left hs)
      (monMap_mono K Y Finset.subset_union_right ht)⟩
  | smul r a _ ha =>
    obtain ⟨s,hs⟩ := ha
    exact ⟨s,Submodule.smul_mem _ r hs⟩

theorem common_denominator (K : Type*) [Field K] [Algebra K E] (Y : ι → E)
    {τ : Type*} [Finite τ] (f : τ → E) (h : ∀ i, f i ∈ IntermediateField.adjoin K (Set.range Y)) :
    ∃ (s : Finset (List ι)) (d : s → K), monMap K Y s d ≠ 0 ∧
      ∀ i, monMap K Y s d * f i ∈ LinearMap.range (monMap K Y s) := by
  classical
  let R := Algebra.adjoin K (Set.range Y)
  let := Fintype.ofFinite τ
  have aux (t : Finset τ) : ∃ b ∈ R, b ≠ 0 ∧ ∀ i ∈ t, b * f i ∈ R := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,R.one_mem,one_ne_zero,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨b,hb,hn,ht⟩ := ih
      obtain ⟨a,ha,d,hd,he⟩ := IntermediateField.mem_adjoin_iff_div.mp (h i)
      by_cases hz : d = 0
      · rw [hz,div_zero] at he
        refine ⟨b,hb,hn,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [he,mul_zero]; exact R.zero_mem
        · exact ht _ hj
      refine ⟨b*d,R.mul_mem hb hd,mul_ne_zero hn hz,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [he,mul_assoc,mul_div_cancel₀ _ hz]
        exact R.mul_mem hb ha
      · rw [mul_right_comm]
        exact R.mul_mem (ht _ hj) hd
  obtain ⟨b,hb,hn,hf⟩ := aux Finset.univ
  obtain ⟨t,ht⟩ := monMap_exists K Y hb
  choose u hu using fun i => monMap_exists K Y (hf i (Finset.mem_univ _))
  let s := t ∪ Finset.univ.biUnion u
  have hm : b ∈ LinearMap.range (monMap K Y s) := monMap_mono K Y Finset.subset_union_left ht
  obtain ⟨d,hd⟩ := hm
  refine ⟨s,d,hd.symm ▸ hn, fun i => ?_⟩
  rw [hd]
  exact monMap_mono K Y (Finset.Subset.trans (Finset.subset_biUnion_of_mem u (Finset.mem_univ i))
    Finset.subset_union_right) (hu i)

end IET.Extraction.Regular
end
