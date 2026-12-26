module

public import IET.ExtractionModuloLayer

/-! # Transfer of a finite coefficient alphabet from a layer to a simple factor -/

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

open scoped Matrix
open IET.Coefficient

variable {G a : Type*} [AddCommGroup G] [Countable G] [Algebra (Laurent G) K]
    [IsFractionRing (Laurent G) K] [Fintype a]

local notation "φ₀" => algebraMap (Laurent G) K
local notation "𝓡" => rational X G K

variable {α : Motion s A} {U V C D : X → Submodule K A} {m : Type*}

theorem Axis.long [FiniteDimensional K A] (P : Axis μ S J α U V B) (hS : MeasurePreserving S μ μ)
    (hp : Piece μ S (act α) J.Good U V) (hd : Stable μ S (act α) J.Good D) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, ∀ v ∈ V x ⊓ D x,
      travel S (act α) x n v ∈ V (S^[n] x) ⊓ D (S^[n] x) ∧
      P.D (S^[n] x) (travel S (act α) x n v) = travel S (act P.β) x n (P.D x v) := by
  have hall := ae_all_iff.mpr fun n => (hS.iterate n).quasiMeasurePreserving.ae
    ((stable_inf hp.hi hd).moves.and P.carries)
  filter_upwards [hall] with x hx n v hv
  induction n with
  | zero => exact ⟨hv,rfl⟩
  | succ n ih =>
    obtain ⟨hm,hc⟩ := hx n
    rw [Function.iterate_succ_apply',travel,travel,Function.comp_apply,Function.comp_apply]
    exact ⟨(image_mem (α _).injective hm _).mpr ih.1,
      (hc _ ih.1.1).trans (congrArg (act P.β _) ih.2)⟩

theorem Axis.bot (P : Axis μ S J α U V B) :
    ∀ᵐ x ∂μ, ∀ v ∈ V x ⊓ (⊥ : Submodule K A), P.D x v = 0 :=
  .of_forall fun x v hv => by rw [show v = 0 from hv.2, map_zero]

theorem Axis.top (P : Axis μ S J α U V B) :
    ∀ᵐ x ∂μ, ∀ b, ∃ v ∈ V x ⊓ (⊤ : Submodule K A), P.D x v = b := by
  filter_upwards [P.coord] with x hx b
  exact ⟨P.L x b,⟨hx.lift b,trivial⟩,hx.sectionMap b⟩

theorem Layer.presented [FiniteDimensional K A] [Fintype m]
    (h : Layer μ S G a s α C D) (P : Axis μ S 𝓡 α U V (m → K))
    (hS : MeasurePreserving S μ μ) (hp : Piece μ S (act α) (𝓡).Good U V)
    (hc : (𝓡).Good C) (hd : Stable μ S (act α) (𝓡).Good D)
    (hlo : ∀ᵐ x ∂μ, ∀ v ∈ V x ⊓ C x, P.D x v = 0)
    (hhi : ∀ᵐ x ∂μ, ∀ b, ∃ v ∈ V x ⊓ D x, P.D x v = b) :
    Presented μ S G a s (act P.β) := by
  classical
  let F (x : X) := V x ⊓ D x
  have hf : (𝓡).Good F := (stable_inf hp.hi hd).good
  obtain ⟨L,R,hL,hR,hr,hm⟩ := h
  obtain ⟨Γ,hΓ,hg⟩ := hf.sectionMap P.hD hhi
  obtain ⟨E,hE,he⟩ := hf.testMap hc P.hD (hlo.mono fun _ hx v hv => hx v ⟨hv.1.1,hv.2⟩)
  let good (x : X) (n : ℕ) (M : Matrix a a (Laurent G)) :=
    (∀ i j z, (M i j).coeff z ∈ ({0,1} : Set ℂ)) ∧
      ∀ v ∈ D x, R (S^[n] x) (change S s x n ∘ (M.map φ₀ *ᵥ L x v)) -
        travel S (act α) x n v ∈ C (S^[n] x)
  let A' x n := if h : ∃ M, good x n M then h.choose else 0
  have ha : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → good x n (A' x n) := by
    filter_upwards [hm] with x hx n hn
    have h : ∃ M, good x n M := hx n hn
    rw [show A' x n = h.choose by simp [A',h]]
    exact h.choose_spec
  refine ⟨_,_,A',{0,1},by simp,hL.comp hΓ,hE.comp hR,?_,
    ha.mono (fun _ hx n hn => (hx n hn).1),?_⟩
  · filter_upwards [hg,he,hr] with x hx hy hz b
    obtain ⟨hv,hb⟩ := hx b
    exact (hy _ hv _ (hz _ hv.2)).trans hb
  · have hall := ae_all_iff.mpr fun n => (hS.iterate n).quasiMeasurePreserving.ae he
    filter_upwards [hg,hall,P.long hS hp hd,ha] with x hx hy hz hh n hn b
    obtain ⟨hv,hb⟩ := hx b
    obtain ⟨hu,hu'⟩ := hz n _ hv
    rw [hb] at hu'
    exact (hy n _ hu _ ((hh n hn).2 _ hv.2)).trans hu'

end IET.Extraction
end
