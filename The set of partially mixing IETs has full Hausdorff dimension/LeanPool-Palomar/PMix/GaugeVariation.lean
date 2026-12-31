module

public import PMix.GaugePair
public import PMix.OrbitRatio
public import PMix.OrbitShift

/-! # A quantitative change-of-coordinates estimate for unit phases -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


open scoped ComplexConjugate
variable {a b p : X → ℂ}

def IsPhase (f : X → ℂ) := Measurable f ∧ ∀ x, ‖f x‖ = 1

theorem IsPhase.int [IsFiniteMeasure m] (h : IsPhase p) : Integrable p m :=
  test_int h.1 (fun x ↦ (h.2 x).le)

theorem IsPhase.pair (h : IsPhase p) : IsPhase (pairPhase p) :=
  ⟨mpairPhase h.1,pair_unit h.2⟩

theorem IsPhase.pow (h : IsPhase p) (k : ℕ) : IsPhase (fun x ↦ p x ^ k) :=
  ⟨h.1.pow_const k,fun x ↦ by rw [norm_pow,h.2,one_pow]⟩

theorem IsPhase.comp (h : IsPhase p) {g : Y → X} (hg : Measurable g) :
    IsPhase (p ∘ g) := ⟨h.1.comp hg,fun _ ↦ h.2 _⟩

theorem gauge_variation [IsFiniteMeasure ν] {t : ℝ} (ht : Measurable (T.together.move t))
    (ha : IsPhase a) (hb : IsPhase b) (hp : IsPhase p)
    (h : ∀ x, a x * p x = p (T.move t x) * b x) :
    variation ν T.together (pairPhase p) t ≤ diff ν a + diff ν b := by
  have hi := (delta_int (ν:=ν) ha.1 (fun x ↦ (ha.2 x).le)).norm
  have hj := (delta_int (ν:=ν) hb.1 (fun x ↦ (hb.2 x).le)).norm
  unfold diff
  rw [← integral_add hi hj]
  exact integral_mono (((hp.pair.comp ht).int.sub hp.pair.int).norm)
    (hi.add hj) (pair_gap (q:=p ∘ T.move t) ha.2 hb.2 hp.2 h)

end PMix.Twist
