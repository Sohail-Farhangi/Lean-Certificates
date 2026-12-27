module
public import Szemeredi.GraphCompose

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Minimal stationary factors without spectral calculus

Use a minimal closed left ideal of the admissible semigroup itself.
The graph operator reverses multiplication. For x fixed by the selected
idempotent E, the ideal identity gives E(A(Bx)) = x with ‖A(Bx)‖ ≤ ‖x‖.
Strict convexity then gives A(Bx) = x.
-/
attribute [local instance] Ultrafilter.semigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem equal_of_contract {P : E →L[ℝ] E} (hp : ∀ x, ‖P x‖ ≤ ‖x‖)
    {x z : E} (hx : P x = x) (hz : P z = x) (hl : ‖z‖ ≤ ‖x‖) : z = x := by
  have h := hp (z + x)
  rw [map_add,hx,hz,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hl 2
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖x‖) h 2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [parallelogram_law_with_norm ℝ z x,norm_nonneg (z-x)]

variable {M : Type*} [Semigroup M]

theorem select_minimal (S : Set (Ultrafilter M)) (hne : S.Nonempty) (hc : IsClosed S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) :
    ∃ e ∈ S, e*e = e ∧ ∀ a ∈ S, ∃ b ∈ S, b*(a*e) = e := by
  let A : Subsemigroup (Ultrafilter M) := ⟨S,fun {x y} hx hy => hm x hx y hy⟩
  let : Nonempty A := hne.to_subtype
  let : CompactSpace A := isCompact_iff_compactSpace.mp hc.isCompact
  have ht (a : A) : Continuous (· * a) :=
    ((Ultrafilter.continuous_mul_left a.val).comp continuous_subtype_val).subtype_mk
      (fun x => A.mul_mem x.property a.property)
  obtain ⟨e,he,h⟩ := Stationary.minimal_left ht
  refine ⟨e.val,e.property,congrArg Subtype.val he,fun a ha => ?_⟩
  obtain ⟨b,hb⟩ := h ⟨a,ha⟩
  exact ⟨b.val,b.property,congrArg Subtype.val hb⟩

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MetrizableSpace X] [SecondCountableTopology X] [CompactSpace X]
namespace Motion
variable {D : Motion M X} {ν ρ : ProbabilityMeasure X} {p q : Ultrafilter M}

theorem Proper.op_same (h : D.Proper ν) (hp : D.Sends ν ρ p)
    (hq : D.Sends ν ρ q) (he : p = q) :
    (h.join hp).op = (h.join hq).op := by subst q; rfl

theorem Proper.invariant (h : D.Proper ν) (k : D.Proper ρ)
    (hp : D.Sends ρ ρ p) (hq : D.Sends ν ρ p) (he : p*p = p) :
    (h.join hq).op = (h.join hq).op.comp (k.join hp).op :=
  (h.op_same (hp.mul hq) hq he).symm.trans (h.composition k hp hq)

theorem Proper.idem (k : D.Proper ρ) (hp : D.Sends ρ ρ p) (he : p*p = p) (x : Hilb ρ) :
    (k.join hp).op ((k.join hp).op x) = (k.join hp).op x :=
  DFunLike.congr_fun (k.invariant k hp hp he).symm x

theorem Proper.projection (k : D.Proper ρ) (hp : D.Sends ρ ρ p) (he : p*p = p) :
    (k.join hp).op = Q (k.join hp).factor_le :=
  (k.join hp).op_eq_Q (k.idem hp he)

theorem Proper.minimum (k : D.Proper ρ) (S : Set (Ultrafilter M))
    (hne : S.Nonempty) (hc : IsClosed S) (hm : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)
    (hs : ∀ a ∈ S, D.Sends ρ ρ a) :
    ∃ e, ∃ he : e ∈ S, e*e = e ∧ ∀ x : Hilb ρ,
      (k.join (hs e he)).op x = x ↔ ∀ a, ∀ ha : a ∈ S, a*a = a →
        (k.join (hs a ha)).op x = x := by
  obtain ⟨e,he,hee,h⟩ := select_minimal S hne hc hm
  refine ⟨e,he,hee,fun x => ⟨?_,fun hx => hx e he hee⟩⟩
  intro hx a ha haa
  obtain ⟨b,hb,hbe⟩ := h a ha
  let E := k.join (hs e he)
  let A := k.join (hs a ha)
  let B := k.join (hs b hb)
  have hcomp : E.op (A.op (B.op x)) = x := by
    have hcalc := k.op_same ((hs b hb).mul ((hs a ha).mul (hs e he))) (hs e he) hbe
    rw [k.composition k (hs b hb) ((hs a ha).mul (hs e he)),
      k.composition k (hs a ha) (hs e he)] at hcalc
    exact (DFunLike.congr_fun hcalc x).trans hx
  have heq := equal_of_contract E.op_norm hx hcomp ((A.op_norm _).trans (B.op_norm x))
  exact (congrArg A.op heq.symm).trans ((k.idem (hs a ha) haa _).trans heq)

end Motion
end Szemeredi.Graph
