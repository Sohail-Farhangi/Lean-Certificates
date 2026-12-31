module

public import PMix.TraceTape

/-! # The countable catalogue reproduces every bounded segment -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set PMix.Trace
variable {A : Type*} (R : RoofMap A)

variable {K : Subfield ℝ} {ι α : Type*} [Nonempty α]

theorem playback (hr : ∀ x, R.roof x ∈ K) (tag : A → ι) (G : ι → ℝ → α)
    (x : A) (a b : ℝ) : ∃ E : Tape K ι, ∀ t ∈ Icc a b,
      G (tag (R.project (x,t)).val.1) (R.project (x,t)).val.2 = showTape G E t := by
  classical
  let E := (Finset.Icc (R.exponent (x,a)) (R.exponent (x,b))).image (R.record hr tag x)
  refine ⟨E,fun t ht ↦ ?_⟩
  have hm : ∃ z, window E t z := by
    refine ⟨R.record hr tag x (R.exponent (x,t)),Finset.mem_image.mpr
      ⟨_,Finset.mem_Icc.mpr ⟨R.exp_mono x ht.1,R.exp_mono x ht.2⟩,rfl⟩,?_⟩
    have hh := R.exp_spec (x,t)
    rw [R.deck_time] at hh
    exact hh
  rw [showTape,dite_eq_left hm]
  have hd := hm.choose_spec.2
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm.choose_spec.1
  rw [← hi] at hd ⊢
  have he : R.exponent (x,t) = i := R.exp_eq _ (by rw [R.deck_time]; exact hd)
  simp only [project,he,R.deck_time x t i]
  rfl

end PMix.RoofMap
