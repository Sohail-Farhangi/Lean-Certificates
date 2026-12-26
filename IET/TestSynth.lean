module
public import IET.TestGram
public import IET.TestCover
public import IET.QuotientPhase
public import Mathlib.RingTheory.Localization.Integer

/-! # Clearing denominators and taking the span of the finite systems -/

@[expose] public section
noncomputable section
namespace IET.Tests
open MeasureTheory Module ProbabilityTheory Extraction
open scoped ComplexConjugate Matrix
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

open IET.QuotientLine IET.Coefficient AddMonoidAlgebra
variable {k : ℕ} {A : Type*} [AddCommGroup A] [Module (Scalars k) A]

local notation "G" => (Fin k → ℤ)
local notation "K" => Scalars k
local notation "φ" => algebraMap (Polys k) (Scalars k)

def synth (e : I → A) (s : Finset G) (v : I × s → ℂ) : A :=
  ∑ j, φ (single (j.2 : G) (v j)) • e j.1

omit [MeasurableSpace X] in
theorem synth_add (e : I → A) (s : Finset G) (v w : I × s → ℂ) :
    synth e s (v + w) = synth e s v + synth e s w := by
  simp only [synth,Pi.add_apply,single_add,map_add,add_smul,Finset.sum_add_distrib]

theorem synth_mul (e : I → A) (s : Finset G) (v : I × s → ℂ) (c : ℂ) :
    synth e s (c • v) = φ (single 0 c) • synth e s v := by
  simp only [synth,Finset.smul_sum,smul_smul,← map_mul,single_mul_single,zero_add,
    Pi.smul_apply,smul_eq_mul]

theorem synth_sum (e : I → A) (s : Finset G) {D : Type*}
    (t : Finset D) (v : D → I × s → ℂ) :
    synth e s (∑ i ∈ t, v i) = ∑ i ∈ t, synth e s (v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [synth]
  | insert i t hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,synth_add,ih]

theorem clear (e : Basis I K A) (a : A) : ∃ (q : K), q ≠ 0 ∧
    ∃ (s : Finset G) (v : I × s → ℂ), synth e s v = q • a := by
  classical
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polys k)) (fun i => e.repr a i)
  have hn : φ d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  have hp : ∀ i, ∃ p : Polys k, φ p = φ d * e.repr a i := by
    intro i
    obtain ⟨p,hp⟩ := hd i
    exact ⟨p,by rwa [← Algebra.smul_def]⟩
  choose p hp using hp
  let s := Finset.univ.biUnion (fun i => (p i).coeff.support)
  have hs (i : I) : ∑ g : s, single (g : G) ((p i).coeff g) = p i := by
    rw [← Finset.sum_subtype s (p := fun g => g ∈ s) (fun _ => Iff.rfl)
      (fun g => single g ((p i).coeff g))]
    have hsub : (p i).coeff.support ⊆ s :=
      fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
    rw [← Finset.sum_subset hsub (by
      intro g _ h
      simp [Finsupp.notMem_support_iff.mp h])]
    exact sum_coeff_single _
  refine ⟨φ d, hn, s, fun j => (p j.1).coeff j.2, ?_⟩
  rw [synth,Fintype.sum_prod_type]
  simp only [← Finset.sum_smul, ← map_sum,hs,hp,mul_smul,← Finset.smul_sum,e.sum_repr]

theorem reg_monomial {v : X → ℂ} (h : Measurable v) (g : G) :
    (rational X G K).reg (fun x => φ (single g (v x))) := by
  refine ⟨fun x => single g (v x),fun _ => 1,?_, PolynomialFamily.const _,fun _ => by simp⟩
  intro b
  simp only [coeff_single,Finsupp.single_apply]
  by_cases hh : g = b
  · simpa only [ite_eq_left hh] using h
  simp only [ite_eq_right hh]
  exact measurable_const

theorem reg_synth (e : I → A) (s : Finset G) {v : X → I × s → ℂ}
    (hv : (complex X).Vec v) :
    (rational X G K).Vec (fun x => synth e s (v x)) := by
  exact Regular.Vec.sum Finset.univ (fun j x => φ (single (j.2 : G) (v x j)) • e j.1)
    fun j => ((rational X G K).constant _).smul
      (reg_monomial (k := k) (v := fun x => v x j) (hv (LinearMap.proj j)) j.2)

variable [FiniteDimensional (Scalars k) A]

theorem good_system (e : Basis I K A)
    (V : ∀ s : Finset G, X → Submodule ℂ (I × s → ℂ))
    (hv : ∀ s, (complex X).Good (V s))
    : ∃ U : X → Submodule K A, (rational X G K).Good U ∧
      ∀ (x : X) (W : Submodule K A),
        (∀ s v, synth e s v ∈ W ↔ v ∈ V s x) → U x = W := by
  classical
  unfold Regular.Good at hv
  choose p hp hm using hv
  let b (s : Finset G) := Pi.basisFun ℂ (I × s)
  let z (s : Finset G) (i : I × s) (x : X) := synth e s (p s x (b s i))
  let L (s : Finset G) (x : X) := Fintype.linearCombination K (fun i => z s i x)
  have hL (s) : (rational X G K).Hom (L s) :=
    Regular.columns (z s) (fun i => reg_synth _ _ (hp s (b s i)))
  refine ⟨fun x => ⨆ s, LinearMap.range (L s x),
    Regular.good_iSup rational_glues _ (fun s => (hL s).range),?_⟩
  intro x W he
  symm
  apply le_antisymm
  · intro a ha
    obtain ⟨q,hq,s,v,heq⟩ := clear e a
    have hv := (he s v).mp (heq.symm ▸ W.smul_mem q ha)
    have hz : q • a ∈ LinearMap.range (L s x) := by
      refine ⟨fun i => φ (single 0 ((b s).repr v i)), ?_⟩
      conv_rhs => rw [← heq,← (hm s x).map_id v hv]
      have he' : p s x v = ∑ i, (b s).repr v i • p s x (b s i) := by
        simpa only [map_sum,map_smul] using (congrArg (p s x) ((b s).sum_repr v)).symm
      rw [he',synth_sum]
      simp only [L,Fintype.linearCombination_apply,z,synth_mul]
    exact le_iSup (fun s => LinearMap.range (L s x)) s
      (by simpa only [inv_smul_smul₀ hq] using
        (LinearMap.range (L s x)).smul_mem q⁻¹ hz)
  · apply iSup_le
    intro s
    rintro _ ⟨v,rfl⟩
    simp only [L,Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => W.smul_mem _
      ((he s _).mpr ((hm s x).map_mem _))

end IET.Tests
end
