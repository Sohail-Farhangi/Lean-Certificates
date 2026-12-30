module

public import Sharp.BooleanProduct
public import Sharp.SpinObservable
public import Sharp.GroupWitness

/-! # Appendix B: the full result for the countably infinite Boolean group -/

@[expose] public section

noncomputable section
open Real MeasureTheory

namespace Sharp

variable {s t : ℝ}

theorem spin_witness (hs : 2 < s) (ν : Measure BoolDual) [IsProbabilityMeasure ν]
    (hn : ∀ g ∈ boolFamily s, (∫ ω, chi g ω ∂ν) = -alpha s) :
    RealWitness (boolFamily s) s (signAction ν) (spinFunc s) where
  bounded := spinFunc_lp _ _ _
  L2 := spinFunc_lp _ _ _
  unit := by
    have he := spinFunc_corr ν hs 0
    have ha : 0 < 1 + alpha s := by linarith [alpha_pos hs]
    rw [show chi 0 = fun _ => 1 by funext; simp [chi],integral_const,
      probReal_univ,one_smul,add_comm (alpha s),div_self ha.ne'] at he
    simpa only [Action.zero,sq] using he
  mean := spinFunc_mean ν hs
  pos := by rw [spinFunc_mean ν hs]; exact sqrt_pos.mpr (beta_pos hs)
  vanish := fun g hg => by rw [spinFunc_corr ν hs,hn g hg,add_neg_cancel,zero_div]

def BooleanExtremal (R : Set BoolGroup) (s : ℝ) : Prop :=
  (∀ t : ℝ, GroupNice R t ↔ s ≤ t) ∧ ¬ GroupVdC R ∧
    ∃ (μ : Measure SignSpace) (_ : IsProbabilityMeasure μ)
      (S : Action BoolGroup μ) (f : SignSpace → ℝ), RealWitness R s S f

theorem boolean_extremal (hs : 2 < s) : BooleanExtremal (boolFamily s) s := by
  obtain ⟨ν,hν,hχ⟩ := negative_boolean hs
  have hw := spin_witness hs ν hχ
  exact ⟨fun _ => ⟨fun e => le_of_not_gt fun h => hw.obstruct hs h e,
    GroupNice.mono (boolean_nice hs) (Set.Subset.refl _)⟩,hw.not_vdc,
    signLaw ν, inferInstance, signAction ν, spinFunc s, hw⟩

/-- Theorem B.1, including the explicit measure-preserving action and real witness. -/
theorem boolean_main (hs : 2 < s) :
    ∃ R : Set BoolGroup, 0 ∉ R ∧ BooleanExtremal R s :=
  ⟨boolFamily s, bool_zero s, boolean_extremal hs⟩

theorem boolean_strict (ht : 2 < t) (h : t < s) : boolFamily s ⊂ boolFamily t := by
  constructor
  · rintro g ⟨i,hi,hg⟩
    exact ⟨i,h.le.trans hi,hg⟩
  · intro e
    have hn : GroupNice (boolFamily s) t := GroupNice.mono (boolean_nice ht) e le_rfl
    exact h.not_ge (((boolean_extremal (ht.trans h)).1 t).mp hn)

theorem boolean_nested :
    ∃ R : ℝ → Set BoolGroup, (∀ s, 2 < s → 0 ∉ R s ∧ BooleanExtremal (R s) s) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t :=
  ⟨boolFamily, fun s hs => ⟨bool_zero s,boolean_extremal hs⟩,fun _ _ ht h => boolean_strict ht h⟩

end Sharp
