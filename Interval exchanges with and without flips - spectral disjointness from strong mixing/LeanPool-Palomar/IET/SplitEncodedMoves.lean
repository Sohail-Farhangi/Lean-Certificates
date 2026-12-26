module

public import IET.SplitEncoding

/-! # Equivariance of the rational interpolation procedure -/

@[expose] public section
noncomputable section
namespace IET.Split.Object

open Module IET.Extraction IET.Extraction.Regular

variable {K E A ι κ : Type*} [Field K] [Field E] [Algebra K E]
  [AddCommGroup A] [Module K A] {R S : Object K E A ι κ}
  {σ : K ≃+* K} {τ : E ≃+* E}

structure Moves (R S : Object K E A ι κ) (σ : K ≃+* K) (τ : E ≃+* E) : Prop where
  base : ∀ c, τ (algebraMap K E c) = algebraMap K E (σ c)
  tag : ∀ i, τ (R.Y i) = S.Y i
  fwd : ∀ a ∈ R.D, ∃ b ∈ S.D, S.ℓ b = σ (R.ℓ a) ∧ ∀ i, S.obs i b = τ (R.obs i a)
  rev : ∀ b ∈ S.D, ∃ a ∈ R.D, S.ℓ b = σ (R.ℓ a) ∧ ∀ i, S.obs i b = τ (R.obs i a)

namespace Moves

theorem evaluation (h : Moves R S σ τ) (s : Finset (List ι)) (d : s → K) :
    S.eval s (σ ∘ d) = τ (R.eval s d) := by
  have e (l : List ι) : mon S.Y l = τ (mon R.Y l) := by
    induction l with
    | nil => simp [mon]
    | cons i l ih =>
      change S.Y i * mon S.Y l = τ (R.Y i * mon R.Y l)
      rw [map_mul,h.tag,ih]
  simp only [eval,monMap,Fintype.linearCombination_apply,Algebra.smul_def,
    map_sum,map_mul,h.base,Function.comp_apply,e]

theorem in_range (h : Moves R S σ τ) (s : Finset (List ι)) (x : E) :
    τ x ∈ LinearMap.range (S.eval s) ↔ x ∈ LinearMap.range (R.eval s) := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨σ.symm ∘ b,τ.injective ?_⟩
    rw [← h.evaluation,show σ ∘ (σ.symm ∘ b) = b from funext fun _ => σ.apply_symm_apply _]
    exact hb
  rintro ⟨b,rfl⟩
  exact ⟨σ ∘ b,h.evaluation s b⟩

theorem den (h : Moves R S σ τ) (s : Finset (List ι)) (d : s → K) :
    σ ∘ d ∈ S.den s ↔ d ∈ R.den s := by
  constructor
  · intro hd a ha i
    obtain ⟨b,hb,-,he⟩ := h.fwd _ ha
    have hm := hd b hb i
    rw [h.evaluation,he,← map_mul,h.in_range] at hm
    exact hm
  intro hd b hb i
  obtain ⟨a,ha,-,he⟩ := h.rev _ hb
  rw [h.evaluation,he,← map_mul,h.in_range]
  exact hd _ ha _

theorem code (h : Moves R S σ τ) (s : Finset (List ι)) (d : s → K) (a b : A)
    (he : ∀ i, S.obs i b = τ (R.obs i a)) (w : Code κ s → K) (i : κ) :
    S.eval s (row s i (σ ∘ w)) = S.eval s (σ ∘ d) * S.obs i b ↔
    R.eval s (row s i w) = R.eval s d * R.obs i a := by
  change S.eval s (σ ∘ row s i w) = _ ↔ _
  rw [h.evaluation,h.evaluation,he,← map_mul,τ.injective.eq_iff]

theorem words (h : Moves R S σ τ) (s : Finset (List ι)) (d : s → K) (w : Code κ s → K) :
    σ ∘ w ∈ S.words s (σ ∘ d) ↔ w ∈ R.words s d := by
  constructor
  · rintro ⟨⟨b,z⟩,⟨hb,ht,hz⟩,he⟩
    change z = σ ∘ w at he
    subst z
    obtain ⟨a,ha,hl,hobs⟩ := h.rev _ hb
    exact ⟨(a,w),⟨ha,σ.injective (ht.trans hl),fun i => (h.code s d a b hobs w i).mp (hz i)⟩,rfl⟩
  rintro ⟨⟨a,z⟩,⟨ha,ht,hz⟩,he⟩
  change z = w at he
  subst z
  obtain ⟨b,hb,hl,hobs⟩ := h.fwd _ ha
  exact ⟨(b,σ ∘ w),⟨hb,(congrArg σ ht).trans hl.symm,
    fun i => (h.code s d a b hobs w i).mpr (hz i)⟩,rfl⟩

variable [Fintype κ] [DecidableEq κ] [DecidableEq ι]

omit [Fintype κ] [DecidableEq κ] in
theorem denom (h : Moves R S σ τ) (t : Trial ι κ) :
    S.denom t = σ ∘ R.denom t := selected_natural σ _ _ (h.den t.1) _

theorem word (h : Moves R S σ τ) (t : Trial ι κ) :
    S.word t = σ ∘ R.word t := by
  unfold Object.word
  rw [h.denom t]
  exact selected_natural σ _ _ (h.words _ _) _

theorem works (h : Moves R S σ τ) (t : Trial ι κ) :
    S.Works t ↔ R.Works t := by
  unfold Works
  rw [h.denom,h.evaluation,h.word,Function.comp_apply,map_ne_zero_iff τ τ.injective,
    map_ne_zero_iff σ σ.injective]

theorem value (h : Moves R S σ τ) (t : Trial ι κ) (ht : R.Works t) {a b : A}
    (ha : (a,R.word t) ∈ R.graph t.1 (R.denom t))
    (hb : (b,S.word t) ∈ S.graph t.1 (S.denom t)) (i : κ) :
    τ (R.obs i a) = S.obs i b := by
  have h1 := ha.2.2 i
  have h2 := hb.2.2 i
  change R.eval _ (row _ i (R.word t)) = R.eval _ _ * R.obs i a at h1
  change S.eval _ (row _ i (S.word t)) = S.eval _ _ * S.obs i b at h2
  rw [h.denom,h.word] at h2
  change S.eval t.1 (σ ∘ row t.1 i (R.word t)) = _ at h2
  rw [h.evaluation,h.evaluation,h1,map_mul] at h2
  exact mul_left_cancel₀ ((map_ne_zero_iff τ τ.injective).mpr ht.1) h2

end Moves
end IET.Split.Object
end
