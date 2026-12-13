module
public import Szemeredi.TreeCounts
public import Szemeredi.NullIPWords

/-! # The radius-two dependency neighbourhood and its exact cardinality -/
@[expose] public section
noncomputable section
open Set FreeGroup MeasureTheory Filter ProbabilityTheory
namespace Szemeredi.Tree
open NullIP (Letter letter flip)

theorem offset_some (a : Letter) : offset (some a) = letter a := by
  apply FreeGroup.toWord_injective
  rcases a with ⟨i,_|_⟩ <;> simp [offset,FreeGroup.toWord_inv,FreeGroup.invRev]

def walkWord : Site (Fin 2) × Site (Fin 2) → List Letter
  | (none,none) => []
  | (some a,none) => [a]
  | (none,some b) => [flip b]
  | (some a,some b) => if a = b then [] else [flip b,a]

theorem walk_toWord (s : Site (Fin 2) × Site (Fin 2)) :
    ((offset s.2)⁻¹ * offset s.1).toWord = walkWord s := by
  rcases s with ⟨_|a,_|b⟩
  · simp [offset,walkWord]
  · change ((offset (some b))⁻¹ * 1).toWord = [flip b]
    rw [offset_some,mul_one,← NullIP.letter_flip,NullIP.toWord_letter]
  · change ((1:F)⁻¹ * offset (some a)).toWord = [a]
    rw [offset_some,inv_one,one_mul,NullIP.toWord_letter]
  · simp only [walkWord,offset_some]
    split
    · next h => simp [h]
    · next h =>
        have he := (NullIP.ends_letter (flip b)).concat (NullIP.ends_letter a)
          (NullIP.link_flip.mpr h).symm
        rw [← NullIP.letter_flip,he]
        simp only [NullIP.toWord_letter,List.singleton_append]

set_option maxRecDepth 4096 in
theorem walk_word_count : (Finset.univ.image walkWord).card = 17 := by decide

theorem near_exact (x : F) : (near x).card = 17 := by
  let f (y : F) := (y*x⁻¹).toWord
  have hf : Function.Injective f := fun _ _ he => mul_right_cancel (FreeGroup.toWord_injective he)
  rw [← Finset.card_image_of_injective _ hf,near,Finset.image_image]
  have he : f ∘ (fun p : Site (Fin 2) × Site (Fin 2) => (offset p.2)⁻¹ * (offset p.1*x)) =
      walkWord := by
    funext p
    simp only [Function.comp_apply,f,← mul_assoc,mul_inv_cancel_right,walk_toWord]
  rw [he,walk_word_count]

theorem near_iff (x y : F) : y ∈ near x ↔ (y*x⁻¹).norm ≤ 2 := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    rw [← mul_assoc,mul_inv_cancel_right,FreeGroup.norm,walk_toWord]
    rcases p with ⟨_|a,_|b⟩ <;> simp [walkWord]
    split <;> simp
  · intro h
    have hr : FreeGroup.mk (y*x⁻¹).toWord = y*x⁻¹ := FreeGroup.mk_toWord
    rw [FreeGroup.norm] at h
    apply Finset.mem_image.mpr
    have he : ∀ a b : Site (Fin 2), (offset b)⁻¹ * offset a = y*x⁻¹ →
        (offset b)⁻¹ * (offset a*x) = y := by
      intro a b hab
      rw [← mul_assoc,hab,inv_mul_cancel_right]
    cases hw : (y*x⁻¹).toWord with
    | nil =>
      rw [hw] at hr
      refine ⟨(none,none),Finset.mem_univ _,he _ _ ?_⟩
      change (1 : F) = y*x⁻¹ at hr
      simpa [offset] using hr
    | cons a l =>
      cases l with
      | nil =>
        rw [hw] at hr
        refine ⟨(some a,none),Finset.mem_univ _,he _ _ ?_⟩
        rw [offset_some,show (offset none : F) = 1 from rfl,inv_one,one_mul]
        exact hr
      | cons b l =>
        have hl : l = [] := by rw [hw] at h; simpa using h
        subst l
        rw [hw,show [a,b] = [a] ++ [b] from rfl,← FreeGroup.mul_mk] at hr
        refine ⟨(some b,some (flip a)),Finset.mem_univ _,he _ _ ?_⟩
        rw [offset_some,offset_some,NullIP.letter_flip,inv_inv]
        exact hr

theorem ball_two : (ball 2).card = 17 := by
  have h : ball 2 = near (1 : F) := by ext; simp [near_iff]
  rw [h,near_exact]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : F → Ω → ℝ}

theorem variance_seventeen (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (hl : ∀ x, μ.map (U x) = unitLaw) {W : Finset F} (hw : W.Nonempty) :
    (∫ ω, (frequency (minima (fun x => U x ω)) W - 1/5)^2 ∂μ) ≤ 17 / (W.card : ℝ) := by
  have hp : IsProbabilityMeasure unitLaw := by
    constructor
    simp [unitLaw,Real.volume_Icc]
  have h := (variance_bound (selected U) (selected_meas hm) (selected_mass hm hi hl)
    near (K := 17) (fun x => (near_exact x).le) (selected_pair hm hi)
    W (Finset.card_pos.mpr hw)).2
  simpa [observed_eq,Site] using h

end Szemeredi.Tree
