module
public import Covers.Link
public import Covers.Swaps

/-! Concatenation on a quadrant and passage from the initial heights to their negatives. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

def join (f g : ℝ → ℝ → Values) (x y : ℝ) :=
  if y ≤ x then f (x-y) y else g x (y-x)

theorem append {a b c : Level} (ha : Link a b) (hb : Link b c) : Link a c := by
  obtain ⟨f,hf,hf₀,hf₁,fs,A,hA,u⟩ := ha
  obtain ⟨g,hg,hg₀,hg₁,gs,B,hB,v⟩ := hb
  refine ⟨fun x y => join f g |x| |y|,?_,?_,?_,?_,?_⟩
  · have h₁ : Continuous (fun p : ℝ × ℝ => f (|p.1|-|p.2|) |p.2|) :=
      hf.comp ((continuous_fst.abs.sub continuous_snd.abs).prodMk continuous_snd.abs)
    have h₂ : Continuous (fun p : ℝ × ℝ => g |p.1| (|p.2|-|p.1|)) :=
      hg.comp (continuous_fst.abs.prodMk (continuous_snd.abs.sub continuous_fst.abs))
    exact h₁.if_le h₂ continuous_snd.abs continuous_fst.abs (fun x h => by
      rw [h,sub_self,hf₁ _ (abs_nonneg _),hg₀ _ (abs_nonneg _)])
  · intro x hx
    dsimp only
    rw [join,abs_of_nonneg hx,abs_zero,ite_eq_left hx,sub_zero,hf₀ x hx]
  · intro y hy
    dsimp only
    rw [join,abs_of_nonneg hy,abs_zero]
    split
    · next h => rw [le_antisymm h hy,sub_zero,hf₁ _ le_rfl]; ext; simp [lift]
    exact (by rw [sub_zero,hg₁ y hy])
  · intro x y hx hy h
    dsimp only
    rw [abs_of_nonneg hx,abs_of_nonneg hy,join]
    split
    · apply fs _ _ (by linarith) hy (by linarith)
    exact gs _ _ hx (by linarith) (by linarith)
  · let C := ((fun p : ℝ × ℝ => (p.1,p.2-p.1)) '' A) ∪
      ((fun p : ℝ × ℝ => (p.1-p.2,p.2)) '' B)
    have hc : C.Finite := (hA.image _).union (hB.image _)
    let X := fun p : ℝ × ℝ => (-p.1,p.2)
    let Y := fun p : ℝ × ℝ => (p.1,-p.2)
    let D := C ∪ X '' C
    have hd : D.Finite := hc.union (hc.image _)
    refine ⟨D ∪ Y '' D,hd.union (hd.image _),fun x y i => ?_⟩
    obtain ⟨p,hp,e⟩ : ∃ p ∈ C, join f g |x| |y| i = p.1*|x| + p.2*|y| := by
      unfold join
      split
      · obtain ⟨p,hp,e⟩ := u (|x|-|y|) |y| i
        exact ⟨_,Or.inl ⟨p,hp,rfl⟩,by dsimp; rw [e]; ring⟩
      obtain ⟨p,hp,e⟩ := v |x| (|y|-|x|) i
      exact ⟨_,Or.inr ⟨p,hp,rfl⟩,by dsimp; rw [e]; ring⟩
    obtain ⟨q,hq,eq⟩ : ∃ q ∈ D, join f g |x| |y| i = q.1*x + q.2*|y| := by
      rw [e]
      rcases le_total 0 x with h|h
      · exact ⟨p,Or.inl hp,by rw [abs_of_nonneg h]⟩
      exact ⟨X p,Or.inr ⟨p,hp,rfl⟩,by simp [X,abs_of_nonpos h]⟩
    dsimp only
    rw [eq]
    rcases le_total 0 y with h|h
    · exact ⟨q,Or.inl hq,by rw [abs_of_nonneg h]⟩
    exact ⟨Y q,Or.inr ⟨q,hq,rfl⟩,by simp [Y,abs_of_nonpos h]⟩

end Katznelson.Eleven.Charts
end
