module
public import Witness.Expression
public import Witness.Candidates
/-! Simultaneous thinning and one terminal application of polynomial exhaustion. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter Finset
variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}

theorem tame_many (graphs : Graphs g) {P : Set Vector}
    (hP : P.Finite) (h : ∀ f ∈ P, LiftCentered f) (hl : Rich g l) {x : Inputs} (hx : Regular x) :
    ∃ b : Blocks, Rich g (regroup b l) ∧ ∀ f ∈ P, Poly (eval f (onBlocks x b)) := by
  induction P,hP using Set.Finite.induction_on generalizing l x with
  | empty => exact ⟨Blocks.id,by simpa,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨b,hb,ha⟩ := (h a (.inl rfl)).tame graphs _ hl _ hx
    obtain ⟨c,hc,hs⟩ := ih (fun f hf => h f (.inr hf)) hb (hx.cut b)
    refine ⟨b.comp c,hc.comp,?_⟩
    rintro f (e|hf)
    · change f = a at e
      rw [e]
      exact ha.restrict c
    · exact hs _ hf

theorem uniform {C : Type} [Finite C] [Nonempty C] (graphs : Graphs g) (hl : Rich g l)
    {x : Inputs} (hx : Regular x) {P : Set Vector} (hP : P.Finite)
    (h : ∀ f ∈ P, LiftCentered f) (v : L) {δ γ : ℝ} (hd : 0 < δ) (hg : 0 < γ)
    (col : Far ℝ → C) : ∃ E, RightBlock g l ∅ v δ E ∧ ∃ y,
      ∀ f ∈ P, CloseZ γ (eval f x E) ∧ col (y + eval f x E) = col y := by
  obtain ⟨b,hb,hbP⟩ := tame_many graphs hP h hl hx
  let Q := fun f => eval f (onBlocks x b)
  obtain ⟨c,hc,hcP⟩ := phase_thin graphs hb (hP.image Q)
    (by rintro _ ⟨f,hf,rfl⟩; exact hbP _ hf) hg
  let d := b.comp c
  let R := fun f => eval f (onBlocks x d)
  have hh : ∀ p ∈ R '' P, Poly p := by
    rintro _ ⟨f,hf,rfl⟩
    exact (hbP f hf).restrict c
  obtain ⟨E,he,y,hy⟩ := polynomial_collision graphs (show Rich g (regroup d l) from hc.comp)
    (hP.image R) ∅ hh v hd col
  refine ⟨d E,⟨d.pos he.1,by simp,?_⟩,y,fun f hf =>
    ⟨hcP (Q f) ⟨_,hf,rfl⟩ E, hy (R f) ⟨_,hf,rfl⟩⟩⟩
  rw [← regroup_lab]
  exact he.2.2
end Witness
