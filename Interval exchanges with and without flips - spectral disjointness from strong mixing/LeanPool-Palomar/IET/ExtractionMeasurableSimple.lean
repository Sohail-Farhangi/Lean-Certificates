module

public import IET.ExtractionMeasurableAxis

/-! # Simple factors in fixed measurable coordinates -/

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

variable {α : Motion s A} {U V : X → Submodule K A}

theorem Axis.simple [FiniteDimensional K A] [FiniteDimensional K B]
    (R : Axis μ S J α U V B) (h : Piece μ S (act α) J.Good U V) :
    Simple μ S (act R.β) J.Good := by
  intro W hW ht
  let Z (x : X) := V x ⊓ (W x).comap (R.D x)
  have hZ : Stable μ S (act α) J.Good Z := by
    refine ⟨h.hi.good.inf (hW.comap R.hD),?_⟩
    filter_upwards [h.hi.moves,ht,R.carries] with x hx hw hc
    ext y
    obtain ⟨v,rfl⟩ := (α x).surjective y
    change α x v ∈ α x '' (Z x : Set A) ↔ _
    rw [mem_image (α x).injective]
    change (v ∈ V x ∧ R.D x v ∈ W x) ↔
      α x v ∈ V (S x) ∧ R.D (S x) (α x v) ∈ W (S x)
    rw [image_mem (α x).injective hx]
    exact and_congr_right fun hv => by
      rw [hc _ hv,image_mem (R.β x).injective hw]
  have hlo : U ≤ᵐ[μ] Z := by
    filter_upwards [R.coord] with x hx v hv
    refine ⟨hx.le hv, ?_⟩
    change R.D x v ∈ W x
    rw [(hx.ker _ (hx.le hv)).mpr hv]
    exact (W x).zero_mem
  rcases h.simple Z hZ hlo (.of_forall fun _ => inf_le_left) with h₁ | h₁
  · left
    filter_upwards [R.coord,h₁] with x hx he
    apply eq_bot_iff.mpr
    intro w hw
    have hv : R.L x w ∈ Z x :=
      ⟨hx.lift w,show R.D x (R.L x w) ∈ W x by rwa [hx.sectionMap]⟩
    rw [← he] at hv
    exact (hx.sectionMap _).symm.trans ((hx.ker _ (hx.lift w)).mpr hv)
  · right
    filter_upwards [R.coord,h₁] with x hx he
    apply eq_top_iff.mpr
    intro w _
    have hv : R.L x w ∈ Z x := he.symm ▸ hx.lift w
    have hw : R.D x (R.L x w) ∈ W x := hv.2
    rwa [hx.sectionMap] at hw

theorem simple_axis [CharZero K] [FiniteDimensional K A] [IsProbabilityMeasure μ]
    (hS : Ergodic S μ) (h : Piece μ S (act α) J.Good U V) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (Axis μ S J α U V (Fin n → K)) := by
  obtain ⟨a,ha⟩ := ranks hS J α U h.lo
  obtain ⟨b,hb⟩ := ranks hS J α V h.hi
  have hlt := rank_strict ha hb h.le h.ne
  refine ⟨b-a,by omega,axis hS.toMeasurePreserving h.lo h.hi h.le _ ?_⟩
  filter_upwards [ha,hb] with x hx hy
  omega

end IET.Extraction
end
