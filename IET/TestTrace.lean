module
public import IET.TestRecover
public import IET.ClockLine
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Measurable rational trace relations for a matrix density -/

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

open IET.Slide

def augmented {L B : Type*} [Field L] [AddCommGroup B] [Module L B]
    {R : Type*} [CommRing R] [Algebra L R] (F : B →ₗ[L] R) : (B × L) →ₗ[L] R :=
  F.comp (LinearMap.fst _ _ _) - (Algebra.linearMap L R).comp (LinearMap.snd _ _ _)

variable [DecidableEq I]


theorem repr_trace (hm : ∀ p, Measurable fun y => ev y p)
    (J : X → Y → Matrix I I ℂ) (hJ : ∀ i j, Measurable fun z : X × Y => J z.1 z.2 i j)
    (P : Matrix I I K × K) :
    ∃ g : X → Y → ℂ, (Measurable fun z : X × Y => g z.1 z.2) ∧
      ∀ x (s : Law (Polys k) Y), compatible ev s →
        letI := s.valuesAlgebra
        augmented (test K (s.germs (J x))) P = Germ.ofFun (g x) := by
  choose r hr he using rational_repr ev hm
  refine ⟨fun x y => (∑ i, ∑ j, r (P.1 i j) y * J x y j i) - r P.2 y,?_,?_⟩
  · exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((hr _).comp measurable_snd).mul (hJ j i)).sub ((hr _).comp measurable_snd)
  intro x s hs
  let := s.valuesAlgebra
  let H : (Y → ℂ) →+* s.Values := Germ.coeRingHom s.good
  have hh : (fun y => (∑ i, ∑ j, r (P.1 i j) y * J x y j i) - r P.2 y) =
      (∑ i, ∑ j, r (P.1 i j) * fun y => J x y j i) - r P.2 := by
    funext y
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply]
  dsimp only
  rw [hh]
  change (P.1.map s.rational * s.germs (J x)).trace - s.rational P.2 =
    H ((∑ i, ∑ j, r (P.1 i j) * fun y => J x y j i) - r P.2)
  simp only [map_sub,map_sum,map_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.map_apply,fun c => he c s hs]
  rfl

theorem augmented_kernel (hm : ∀ p, Measurable fun y => ev y p)
    (κ : Kernel X Y) [IsFiniteKernel κ]
    (J : X → Y → Matrix I I ℂ) (hJ : ∀ i j, Measurable fun z : X × Y => J z.1 z.2 i j) :
    ∃ U : X → Submodule K (Matrix I I K × K), (rational X G K).Good U ∧
      ∀ x (s : Law (Polys k) Y), compatible ev s → s.good = ae (κ x) →
        letI := s.valuesAlgebra
        U x = LinearMap.ker (augmented (test K (s.germs (J x)))) := by
  let e := finBasis K (Matrix I I K × K)
  choose f hf ht using fun i => repr_trace ev hm J hJ (e i)
  obtain ⟨U,hU,h⟩ := recover ev e κ hm (fun x i => f i x) hf
  exact ⟨U,hU,fun x s he ha => h x s he ha _ (fun i => ht i x s he)⟩

theorem right_inverse {L B : Type*} [Field L] [AddCommGroup B] [Module L B]
    [FiniteDimensional L B] {R : Regular X L} {U : X → Submodule L (B × L)}
    (hU : R.Good U) :
    ∃ P : X → B, R.Vec P ∧ ∀ x, (∃ a : B, (a,1) ∈ U x) → (P x,1) ∈ U x := by
  obtain ⟨p,hp,h⟩ := hU
  let q := LinearMap.snd L B L
  obtain ⟨g,hg,hg'⟩ := ((R.fixed q).comp hp).solve
  refine ⟨_,(hp.apply (hg 1)).map (LinearMap.fst L B L),?_⟩
  rintro x ⟨a,ha⟩
  have he := hg' x (a,1)
  change (p x (g x (p x (a,1)).2)).2 = (p x (a,1)).2 at he
  rw [(h x).map_id _ ha] at he
  have hh := (h x).map_mem (g x 1)
  change ((p x (g x 1)).1,1) ∈ U x
  rwa [← (show p x (g x 1) = ((p x (g x 1)).1,1) from Prod.ext rfl he)]

theorem augmented_mem {L B : Type*} [Field L] [AddCommGroup B] [Module L B]
    {R : Type*} [CommRing R] [Algebra L R] (F : B →ₗ[L] R) (a : B) (t : L) :
    (a,t) ∈ LinearMap.ker (augmented F) ↔ F a = algebraMap L R t := by
  exact sub_eq_zero

def nullTests (U : Submodule K (Matrix I I K × K)) :=
  U.comap (LinearMap.inl K (Matrix I I K) K)

theorem select_trace (hm : ∀ p, Measurable fun y => ev y p)
    (κ : Kernel X Y) [IsFiniteKernel κ]
    (J : X → Y → Matrix I I ℂ) (hJ : ∀ i j, Measurable fun z : X × Y => J z.1 z.2 i j) :
    ∃ (U : X → Submodule K (Matrix I I K)) (C : X → Matrix I I K),
      (rational X G K).Good U ∧ (rational X G K).Vec C ∧
      ∀ x (s : Law (Polys k) Y), compatible ev s → s.good = ae (κ x) →
        Nonempty (Witness s (J x)) →
          U x = domain s (J x) ∧ ∃ W : Witness s (J x), W.C = C x := by
  let R := rational X G K
  obtain ⟨W,hW,h⟩ := augmented_kernel ev hm κ J hJ
  obtain ⟨C,hC,hc⟩ := right_inverse hW
  have hn : R.Good (fun x => nullTests (W x)) :=
    hW.comap (R.fixed (LinearMap.inl K (Matrix I I K) K))
  refine ⟨_,C,Regular.Good.all (tracePair K I).toLinearMap hn (R.bot (A := K)),hC,?_⟩
  rintro x s he ha ⟨D⟩
  let := s.valuesAlgebra
  have hh := h x s he ha
  constructor
  · ext M
    rw [hh]
    change (∀ P, (P,0) ∈ LinearMap.ker (augmented (test K (s.germs (J x)))) →
      tracePair K I M P = 0) ↔ M ∈ dualV (tracePair K I) (test K (s.germs (J x)))
    simp only [augmented_mem,map_zero,mem_dualV]
  · have hd : (D.C,1) ∈ W x := by
      rw [hh,augmented_mem,map_one]
      exact D.normal
    have hn := hc x ⟨D.C,hd⟩
    rw [hh,augmented_mem,map_one] at hn
    exact ⟨⟨C x,hn⟩,rfl⟩

end IET.Tests
end
