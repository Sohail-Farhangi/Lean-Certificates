module
public import Covers.Append

/-! Continuous homogeneous functions on the upper half plane, extended by oddness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

theorem right_arc : Link L0 L28 :=
  (append (append (append (append (piece step0) (append (piece step1) (piece step2))) (append (append (piece step3) (piece step4)) (append (piece step5) (piece step6)))) (append (append (piece step7) (append (piece step8) (piece step9))) (append (append (piece step10) (piece step11)) (append (piece step12) (piece step13))))) (append (append (append (piece step14) (append (piece step15) (piece step16))) (append (append (piece step17) (piece step18)) (append (piece step19) (piece step20)))) (append (append (piece step21) (append (piece step22) (piece step23))) (append (append (piece step24) (piece step25)) (append (piece step26) (piece step27))))))
theorem left_arc : Link L28 L57 :=
  (append (append (append (append (piece step28) (append (piece step29) (piece step30))) (append (append (piece step31) (piece step32)) (append (piece step33) (piece step34)))) (append (append (piece step35) (append (piece step36) (piece step37))) (append (append (piece step38) (piece step39)) (append (piece step40) (piece step41))))) (append (append (append (piece step42) (append (piece step43) (piece step44))) (append (append (piece step45) (piece step46)) (append (piece step47) (piece step48)))) (append (append (append (piece step49) (piece step50)) (append (piece step51) (piece step52))) (append (append (piece step53) (piece step54)) (append (piece step55) (piece step56))))))


def upper (f g : ℝ → ℝ → Values) (x y : ℝ) :=
  if 0 ≤ x then f x y else g y (-x)

theorem upper_exists :
    ∃ h : ℝ → ℝ → Values, Continuous (uncurry h) ∧
    (∀ x, h x 0 = lift L0 x) ∧
    (∀ x y : ℝ, 0 ≤ y → 0 < |x| + y → Safe (h x y)) ∧ Segments h := by
  obtain ⟨f,hf,hf₀,hf₁,fs,A,hA,u⟩ := right_arc
  obtain ⟨g,hg,hg₀,hg₁,gs,B,hB,v⟩ := left_arc
  refine ⟨fun x y => upper f g x |y|,?_,?_,?_,?_⟩
  · have h₁ : Continuous (fun p : ℝ × ℝ => f p.1 |p.2|) :=
      hf.comp (continuous_fst.prodMk continuous_snd.abs)
    have h₂ : Continuous (fun p : ℝ × ℝ => g |p.2| (-p.1)) :=
      hg.comp (continuous_snd.abs.prodMk continuous_fst.neg)
    exact h₁.if_le h₂ continuous_const continuous_fst (fun x h => by
      rw [← h,neg_zero,hf₁ _ (abs_nonneg _),hg₀ _ (abs_nonneg _)])

  · intro x
    dsimp only
    rw [upper,abs_zero]
    split
    · exact hf₀ x (by assumption)
    · rw [hg₁ _ (by linarith)]
      funext i
      simp [lift,reverse]
  · intro x y hy h
    dsimp only
    rw [abs_of_nonneg hy,upper]
    split
    · next e => rw [abs_of_nonneg e] at h; exact fs x y e hy h
    · next e =>
      have hl : x ≤ 0 := by linarith
      rw [abs_of_nonpos hl] at h
      exact gs y (-x) hy (by linarith) (by linarith)
  let L := A ∪ ((fun p : ℝ × ℝ => (-p.2,p.1)) '' B)
  have hl : L.Finite := hA.union (hB.image _)
  let Y := fun p : ℝ × ℝ => (p.1,-p.2)
  refine ⟨L ∪ Y '' L,hl.union (hl.image _),fun x y i => ?_⟩
  obtain ⟨p,hp,e⟩ : ∃ p ∈ L, upper f g x |y| i = p.1*x + p.2*|y| := by
    unfold upper
    split
    · obtain ⟨p,hp,e⟩ := u x |y| i
      exact ⟨p,Or.inl hp,e⟩
    obtain ⟨p,hp,e⟩ := v |y| (-x) i
    exact ⟨_,Or.inr ⟨p,hp,rfl⟩,by dsimp; rw [e]; ring⟩
  dsimp only
  rw [e]
  rcases le_total 0 y with h|h
  · exact ⟨p,Or.inl hp,by rw [abs_of_nonneg h]⟩
  exact ⟨Y p,Or.inr ⟨p,hp,rfl⟩,by simp [Y,abs_of_nonpos h]⟩

end Katznelson.Eleven.Charts
end
