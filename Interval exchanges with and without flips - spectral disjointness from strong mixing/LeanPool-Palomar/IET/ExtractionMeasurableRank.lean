module

public import IET.ExtractionMeasurableQuotient
public import IET.ClockFlag

/-! # Ergodic rank and semilinear transport of measurable factors -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Flags

variable {X K A B M : Type*} [MeasurableSpace X] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M]
    {μ : Measure X} {S : X → X} {J : Regular X K}
    {s : X → K ≃+* K} {σ : K ≃+* K}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

abbrev Motion (s : X → K ≃+* K) (A : Type*) [AddCommGroup A] [Module K A] :=
  ∀ x, A ≃ₛₗ[(s x : K →+* K)] A

variable {α : Motion s A}

def act (α : Motion s A) : X → A → A := fun x => α x

theorem rank_le [FiniteDimensional K A] [FiniteDimensional K B]
    (e : A ≃ₛₗ[(σ : K →+* K)] B) : finrank K A ≤ finrank K B := by
  have hi := (finBasis K A).linearIndependent.map_of_surjective_injectiveₛ
    σ e.toAddEquiv.toAddMonoidHom σ.surjective e.injective (fun r v => e.map_smulₛₗ r v)
  simpa using hi.fintype_card_le_finrank

theorem ranks [FiniteDimensional K A] [CharZero K] [IsProbabilityMeasure μ]
    (hS : Ergodic S μ) (J : Regular X K) (α : Motion s A) :
    HasRanks μ S (act α) J.Good := by
  apply ranks_of_ergodic hS (fun _ h => h.rank)
  refine .of_forall (fun x U V h => ?_)
  have he : U.map (α x).toLinearMap = V := SetLike.coe_injective h
  let e := (α x).ofSubmodules U V he
  exact le_antisymm (rank_le e) (rank_le (σ := (s x).symm) e.symm)

theorem stable_bot (μ : Measure X) (S : X → X) (J : Regular X K) (α : Motion s A) :
    Stable μ S (act α) J.Good (fun _ => ⊥) := by
  refine ⟨J.bot,.of_forall (fun x => ?_)⟩
  simp [act]

theorem stable_top (μ : Measure X) (S : X → X) (J : Regular X K) (α : Motion s A) :
    Stable μ S (act α) J.Good (fun _ => ⊤) := by
  refine ⟨J.top,.of_forall (fun x => ?_)⟩
  simpa only [act,Submodule.top_coe,Set.image_univ] using (α x).surjective.range_eq

theorem full_flag [FiniteDimensional K A] [CharZero K] [IsProbabilityMeasure μ]
    (hS : Ergodic S μ) (J : Regular X K) (α : Motion s A) :
    Nonempty (Flag μ S (act α) J.Good (fun _ => ⊥) (fun _ => ⊤)) :=
  filtration (ranks hS J α) (stable_bot μ S J α) (stable_top μ S J α)
    (.of_forall fun _ => bot_le)

end IET.Extraction
end
