module

public import Szemeredi.MomentsTraceLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
namespace Szemeredi.Moments.Trace
open Szemeredi.Graph (Generator Joining)

variable {Ω Ω' X Y : Type*} {L : MeasurableSpace Ω}
  [mo : MeasurableSpace Ω] [mo' : MeasurableSpace Ω']
  [mx : MeasurableSpace X] [my : MeasurableSpace Y]
  {μ : Measure Ω} {π : Measure Ω'} {ρ : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
  {W V : Ω → X} {U : Ω' → X} {A : Ω' → Y} {B : Ω → Y} {C : Set (Set Y)}


/-! ## Recovering a standard Borel origin from proper faces -/

variable {Z : Type*} [MeasurableSpace Z]

def Determined (μ : Measure Ω) (b : Ω → Y) (x : Ω → Z) : Prop :=
  ∃ r : Y → Z, Measurable r ∧ x =ᵐ[μ] r ∘ b

variable [StandardBorelSpace Z]

def bit (i : ℕ) (z : Z) : Bool := mapNatBool Z z i

theorem bit_meas (i : ℕ) : Measurable (bit (Z := Z) i) :=
  (measurable_pi_apply i).comp (measurable_mapNatBool Z)

theorem determined_of_bits {x : Ω → Z}
    (h : ∀ i, ∃ C, MeasurableSet[my.comap B] C ∧ ∀ᵐ y ∂μ, y ∈ C ↔ bit i (x y) = true) :
    Determined μ B x := by
  classical
  have hh : ∀ i, ∃ E : Set Y, MeasurableSet E ∧ ∀ᵐ y ∂μ, B y ∈ E ↔ bit i (x y) = true := by
    intro i
    obtain ⟨C, ⟨E, he, rfl⟩, hc⟩ := h i
    exact ⟨E, he, hc⟩
  choose E he hc using hh
  let u (y : Y) (i : ℕ) := if y ∈ E i then true else false
  have hu : Measurable u := Measurable.of_eval fun i =>
    Measurable.ite (he i) measurable_const measurable_const
  have emb := (measurable_mapNatBool Z).measurableEmbedding (injective_mapNatBool Z)
  have : Nonempty Z := (nonempty_of_isProbabilityMeasure μ).map x
  refine ⟨emb.invFun ∘ u, emb.measurable_invFun.comp hu, ?_⟩
  filter_upwards [ae_all_iff.mpr hc] with y hy
  have eq : u (B y) = mapNatBool Z (x y) := by
    funext i
    change (if B y ∈ E i then true else false) = bit i (x y)
    rw [if_congr (hy i) rfl rfl]
    cases bit i (x y) <;> simp
  exact ((congrArg emb.invFun eq).trans (emb.leftInverse_invFun _)).symm

open Seeds (Site localField)

variable {d : ℕ}

/-- The missing top face permits recovery of the entire origin, even when
the label is a countable sequence of real numbers. Neither independence
of the input seeds nor a product assumption on the label law is needed. -/
theorem determined_of_proper_faces
    (m : Fin (d+1) → MeasurableSpace Ω')
    (cg : ∀ j, @CountablyGenerated Ω' (m j))
    (T : Site d → Ω' → Ω') (hm : ∀ j, m j ≤ mo')
    (ht : Seeds.OmitsDirection m T) (hp : ∀ s, MeasurePreserving (T s) π π)
    (x : Ω' → Z) (hx : Measurable[localField m univ] x)
    (h₀ : x ∘ T 0 =ᵐ[π] x)
    (he : ∀ i, Seeds.TransitiveSites π (fun s y => bit i (x (T s y))) 0)
    (ha : ∀ s, s ≠ 0 → Measurable[my.comap A] (x ∘ T s)) :
    Determined π A x := by
  apply determined_of_bits
  intro i
  obtain ⟨C, hC, hc⟩ := Seeds.recover_seeded π m cg T hm ht hp
    (bit i ∘ x) ((bit_meas i).comp hx) (he i)
  have hl : Seeds.punctured (fun s y => bit i (x (T s y))) 0 ≤ my.comap A := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact ((bit_meas i).comp (ha j hj)).comap_le
  refine ⟨C, hl _ hC, ?_⟩
  filter_upwards [hc, h₀] with y hy hy₀
  change x (T 0 y) = x y at hy₀
  change y ∈ C ↔ bit i (x (T 0 y)) = true at hy
  rwa [hy₀] at hy

variable {D : X → Z}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure π] in
theorem transfer_recovery (hU : Measurable U) (hV : Measurable V)
    (hA : Measurable A) (hB : Measurable B) (hD : Measurable D)
    (hj : μ.map (fun z => (V z, B z)) = π.map (fun z => (U z, A z)))
    {r : Y → Z} (hr : Measurable r) (he : D ∘ U =ᵐ[π] r ∘ A) :
    D ∘ V =ᵐ[μ] r ∘ B := by
  have hm : MeasurableSet {t : X × Y | D t.1 = r t.2} :=
    measurableSet_eq_fun (hD.comp measurable_fst) (hr.comp measurable_snd)
  exact (ae_map_iff (hV.prodMk hB).aemeasurable hm).mp
    (hj.symm ▸ (ae_map_iff (hU.prodMk hA).aemeasurable hm).mpr he)

theorem trace_of_recovery {hL : L ≤ mo} {hW : Measurable W} {hV : MeasurePreserving V μ ρ}
    (hi : Auxiliary hL hW hV) (hl : Measurable[L] B) (hD : Measurable D)
    (hr : Determined μ B (D ∘ V)) : Determined μ W (D ∘ V) := by
  obtain ⟨r, hr, he⟩ := hr
  apply determined_of_bits
  intro i
  let S : Set X := {x | bit i (D x) = true}
  have hs : MeasurableSet S := ((bit_meas i).comp hD) (measurableSet_singleton true)
  have ha : ∃ E, MeasurableSet[L] E ∧ ∀ᵐ y ∂μ, y ∈ E ↔ y ∈ V ⁻¹' S := by
    refine ⟨{y | bit i (r (B y)) = true},
      ((bit_meas i).comp (hr.comp hl)) (measurableSet_singleton true), ?_⟩
    filter_upwards [he] with y hy
    change bit i ((r ∘ B) y) = true ↔ bit i ((D ∘ V) y) = true
    rw [hy]
  refine Seeds.trace_event (mx.comap W) L hL ha ?_
  have heq := hi (ind ρ hs 1)
  rw [pull_ind] at heq
  have hp : (ind μ (hs.preimage hV.measurable) 1 : Ω → ℝ) =ᵐ[μ]
      (V ⁻¹' S).indicator (1 : Ω → ℝ) := ind_ae _ _
  exact ((Q_ae hL _).trans (condExp_congr_ae hp)).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun a : H μ => (a : Ω → ℝ)) heq)).trans
      ((Q_ae hW.comap_le _).trans (condExp_congr_ae hp)))

theorem trace_exists {hL : L ≤ mo} {hW : Measurable W} {hV : MeasurePreserving V μ ρ}
    {hU : MeasurePreserving U π ρ} {hA : Measurable A} {hB : Measurable B}
    (hi : Auxiliary hL hW hV) (hl : Measurable[L] B)
    (hc : Generator C) (hm : ∀ T, ∀ ht : T ∈ C, Moment hW hV hU hA hB (hc.meas ht))
    (hD : Measurable D) (hr : Determined π A (D ∘ U)) :
    Determined μ W (D ∘ V) := by
  obtain ⟨r, hr, he⟩ := hr
  exact trace_of_recovery hi hl hD ⟨r, hr,
    transfer_recovery hU.measurable hV.measurable hA hB hD (joint_law hi hl hc hm) hr he⟩

end Szemeredi.Moments.Trace
