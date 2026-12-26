module

public import IET.ExtractionMeasurableLaurent

/-! # The field of measurable rational sections over a lattice -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Coefficient

variable {X G K : Type*} [MeasurableSpace X] [AddCommGroup G] [Field K]
  {P Q : X → Laurent G}

variable [Countable G] [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K]
    {u v : X → K}

/-- An actual choice of polynomial numerator and denominator with
measurable coefficients and nowhere-zero denominator. -/
def FractionFamily (G : Type*) [AddCommGroup G] [Algebra (Laurent G) K]
    (u : X → K) : Prop :=
  ∃ P Q : X → Laurent G, PolynomialFamily P ∧ PolynomialFamily Q ∧
    ∀ x, algebraMap (Laurent G) K (Q x) ≠ 0 ∧
      algebraMap (Laurent G) K (P x) = algebraMap (Laurent G) K (Q x) * u x

namespace FractionFamily

local notation "φ" => algebraMap (Laurent G) K

omit [Countable G] in
theorem const (a : K) : FractionFamily G (fun _ : X => a) := by
  obtain ⟨p,q,hn,he⟩ := IsFractionRing.div_surjective (Laurent G) a
  have hq : φ q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hn
  exact ⟨_,_,PolynomialFamily.const p,PolynomialFamily.const q,
    fun _ => ⟨hq,by rw [← he,mul_div_cancel₀ _ hq]⟩⟩

omit [IsFractionRing (Laurent G) K] in
theorem add (hu : FractionFamily G u) (hv : FractionFamily G v) :
    FractionFamily G (fun x => u x + v x) := by
  obtain ⟨a,b,ha,hb,hu⟩ := hu
  obtain ⟨c,d,hc,hd,hv⟩ := hv
  refine ⟨_,_,(ha.mul hd).add (hb.mul hc),hb.mul hd,fun x => ?_⟩
  simp only [map_mul,map_add,(hu x).2,(hv x).2]
  exact ⟨mul_ne_zero (hu x).1 (hv x).1,by ring⟩

omit [IsFractionRing (Laurent G) K] in
theorem mul (hu : FractionFamily G u) (hv : FractionFamily G v) :
    FractionFamily G (fun x => u x * v x) := by
  obtain ⟨a,b,ha,hb,hu⟩ := hu
  obtain ⟨c,d,hc,hd,hv⟩ := hv
  refine ⟨_,_,ha.mul hc,hb.mul hd,fun x => ?_⟩
  simp only [map_mul,(hu x).2,(hv x).2]
  exact ⟨mul_ne_zero (hu x).1 (hv x).1,by ring⟩

theorem test (hu : FractionFamily G u) : MeasurableSet {x | u x = 0} := by
  obtain ⟨a,b,ha,hb,hu⟩ := hu
  have he : {x | u x = 0} = {x | a x = 0} := by
    ext x
    have hn := (hu x).1
    simp only [Set.mem_ofPred_eq, ← (show φ (a x) = 0 ↔ a x = 0 from map_eq_zero_iff φ (IsFractionRing.injective _ _)), (hu x).2,mul_eq_zero,hn,false_or]
  rw [he]
  exact ha.test

theorem inv (hu : FractionFamily G u) : FractionFamily G (fun x => (u x)⁻¹) := by
  classical
  have h := hu.test
  obtain ⟨a,b,ha,hb,hu⟩ := hu
  refine ⟨_,_, (PolynomialFamily.const 0).ite hb h,(PolynomialFamily.const 1).ite ha h,fun x => ?_⟩
  by_cases hx : u x = 0
  · simp [hx]
  · simp only [Set.mem_ofPred_eq, ite_eq_right hx,(hu x).2]
    exact ⟨mul_ne_zero (hu x).1 hx, by rw [mul_assoc,mul_inv_cancel₀ hx,mul_one]⟩

omit [Countable G] [IsFractionRing (Laurent G) K] in
theorem ite (hu : FractionFamily G u) (hv : FractionFamily G v) (s : Set X) (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] : FractionFamily G (fun x => if x ∈ s then u x else v x) := by
  obtain ⟨a,b,ha,hb,hu⟩ := hu
  obtain ⟨c,d,hc,hd,hv⟩ := hv
  refine ⟨_,_, ha.ite hc hs,hb.ite hd hs,fun x => ?_⟩
  by_cases hx : x ∈ s
  · simpa only [ite_eq_left hx] using hu x
  · simpa only [ite_eq_right hx] using hv x

end FractionFamily

def rational (X G K : Type*) [MeasurableSpace X] [AddCommGroup G] [Countable G] [Field K]
    [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K] : Regular X K where
  reg := FractionFamily G
  const := FractionFamily.const
  add := FractionFamily.add
  mul := FractionFamily.mul
  inv := FractionFamily.inv
  test := FractionFamily.test
  glue := FractionFamily.ite

end IET.Extraction
end
