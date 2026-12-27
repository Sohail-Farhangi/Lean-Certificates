module
public import Revision.EHApprox

/-! A single finite-window predictor for a finite measurable observable. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}

open scoped symmDiff Classical
variable {P : Type} [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P]
    {f : Z.Y → P}

theorem predict (ha : MeasurableSet A) {r : ℤ} (hf : Measurable[future Z A r,_] f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (k : ℕ) (p : (Fin k → Bool) → P),
      Z.μ.real {x | f x ≠ p (name Z (bit A) k (Z.R r x))} < ε := by
  let d := ε / ((Fintype.card P:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  choose U hu hs using fun a => ring_approx ha (hf (measurableSet_singleton a)) hd
  choose m hm using (show ∀ a, ∃ k, Determines (name Z (bit A) k ∘ Z.R r) (bit (U a)) from hu)
  let k := univ.sup m
  let codes := fun x a => bit (U a) x
  have hc : Determines (name Z (bit A) k ∘ Z.R r) codes := by
    intro x y h
    exact funext fun a => hm a x y (longer (le_sup (f:=m) (mem_univ a)) r _ _ h)
  obtain ⟨p,hp⟩ := hc.factors
  let enc := fun a : P => fun b => decide (a = b)
  have hi : Injective enc := by
    intro a b h
    simpa [enc] using congrFun h b
  refine ⟨k,invFun enc ∘ p,?_⟩
  let E := fun a => U a ∆ (f ⁻¹' {a})
  have hh : {x | f x ≠ (invFun enc ∘ p) (name Z (bit A) k (Z.R r x))} ⊆ ⋃ a, E a := by
    intro x h
    by_contra hn
    have eq : codes x = enc (f x) := by
      ext a
      have hb : x ∉ E a := fun h => hn (Set.mem_iUnion.mpr ⟨_,h⟩)
      simp only [E,Set.mem_symmDiff,Set.mem_preimage,Set.mem_singleton_iff] at hb
      simp only [codes,bit,enc]
      grind
    rw [hp] at eq
    exact h (by simpa [Function.comp_apply] using
      ((congrArg (invFun enc) eq).trans (leftInverse_invFun hi (f x))).symm)
  apply (measureReal_mono hh).trans_lt
  apply (measureReal_iUnion_fintype_le E).trans_lt
  apply (sum_le_sum (fun a _ => (hs a).le)).trans_lt
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have he' : ((Fintype.card P:ℝ)+1)*d = ε := mul_div_cancel₀ _ (by positivity)
  linarith

end Katznelson.TailBound
end
