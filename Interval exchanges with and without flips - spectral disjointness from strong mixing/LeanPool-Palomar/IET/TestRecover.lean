module
public import IET.TestSynth

/-! # A measurable kernel from almost everywhere polynomial evaluations -/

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

open Filter
variable (ev : Y → Polys k →ₐ[ℂ] ℂ)

def compatible (s : Law (Polys k) Y) : Prop := ∀ y, s.ev y = (ev y).toRingHom

omit [MeasurableSpace Y] in
theorem synth_germ (e : I → A) {s : Law (Polys k) Y} (he : compatible ev s)
    (f : I → Y → ℂ) (d : Finset G) (v : I × d → ℂ) :
    letI := s.valuesAlgebra
    ∀ F : A →ₗ[K] s.Values, (∀ i, F (e i) = Germ.ofFun (f i)) →
      F (synth e d v) = Germ.ofFun (fun y =>
        ∑ j : I × d, ev y (single (j.2 : G) 1) * f j.1 y * v j) := by
  let := s.valuesAlgebra
  intro F hF
  let H : (Y → ℂ) →+* s.Values := Germ.coeRingHom s.good
  have he' : (fun y => ∑ j : I × d, ev y (single (j.2 : G) 1) * f j.1 y * v j) =
      ∑ j : I × d, (fun y => s.ev y (single (j.2 : G) (v j))) * f j.1 := by
    funext y
    simp only [Finset.sum_apply,Pi.mul_apply,he y,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    apply Finset.sum_congr rfl
    intro j _
    have hh : single (j.2 : G) (v j) = v j • (single (j.2 : G) (1 : ℂ)) := by simp
    rw [hh,map_smul,smul_eq_mul]
    ring
  rw [he']
  change _ = H (∑ j : I × d, (fun y => s.ev y (single (j.2 : G) (v j))) * f j.1)
  simp only [synth,map_sum, map_mul, map_smul, hF,Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· * Germ.ofFun (f j.1)) (s.rational_poly (single (j.2 : G) (v j)))

theorem rational_repr (hm : ∀ p, Measurable fun y => ev y p) (c : K) :
    ∃ g : Y → ℂ, Measurable g ∧ ∀ s : Law (Polys k) Y, compatible ev s →
      s.rational c = Germ.ofFun g := by
  obtain ⟨p,q,hq,heq⟩ := IsFractionRing.div_surjective (Polys k) c
  have hn : φ q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  refine ⟨fun y => ev y p / ev y q, (hm _).div (hm _),fun s hs => ?_⟩
  have hu := s.unit_poly ⟨q,hq⟩
  apply hu.mul_left_inj.mp
  change s.rational c * s.polynomial q = _ * s.polynomial q
  rw [← s.rational_poly q,← map_mul, ← heq,div_mul_cancel₀ _ hn,
    s.rational_poly,s.rational_poly]
  apply Germ.coe_eq.mpr
  filter_upwards [s.regular q (nonZeroDivisors.coe_ne_zero ⟨q,hq⟩)] with y hy
  rw [hs y] at hy ⊢
  exact (div_mul_cancel₀ _ hy).symm

variable [FiniteDimensional (Scalars k) A]

theorem recover (e : Basis I K A) (κ : Kernel X Y) [IsFiniteKernel κ]
    (hm : ∀ p, Measurable fun y => ev y p)
    (f : X → I → Y → ℂ) (hf : ∀ i, Measurable fun z : X × Y => f z.1 i z.2) :
    ∃ U : X → Submodule K A, (rational X G K).Good U ∧
      ∀ x (s : Law (Polys k) Y), compatible ev s → s.good = ae (κ x) →
        letI := s.valuesAlgebra
        ∀ F : A →ₗ[K] s.Values, (∀ i, F (e i) = Germ.ofFun (f x i)) →
          U x = LinearMap.ker F := by
  classical
  let b (d : Finset G) (x : X) (j : I × d) (y : Y) :=
    ev y (single (j.2 : G) 1) * f x j.1 y
  have hb (d : Finset G) (j : I × d) : Measurable fun z : X × Y => b d z.1 j z.2 :=
    ((hm _).comp measurable_snd).mul (hf _)
  obtain ⟨U,hU,h⟩ := good_system e _ (fun d => (reg_gram κ (b d) (hb d)).ker)
  refine ⟨U,hU,fun x s he ha => ?_⟩
  let := s.valuesAlgebra
  intro F hF
  apply h x
  intro d v
  rw [LinearMap.mem_ker,LinearMap.mem_ker,Matrix.toLin'_apply,gram_iff κ (b d) (hb d),
    synth_germ ev e he (f x) d v F hF]
  change (Germ.ofFun (fun y => ∑ i, b d x i y * v i) : s.Values) = Germ.ofFun (fun _ : Y => (0 : ℂ)) ↔ _
  rw [Germ.coe_eq, ← ha]
  rfl

end IET.Tests
end
