module

public import PMix.ChartVolume

/-! # The label-height alignment event in a limiting chart -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



def aligned (u : U.states ω) (t : ℝ) : Set (A.Frame u).Points :=
  {a | (A.Frame u).label ((A.Frame u).V.move t a) = (A.Frame u).label a ∧
    (A.Frame u).ht ((A.Frame u).V.move t a) = (A.Frame u).ht a}

theorem maligned (u : U.states ω) (t : ℝ) : MeasurableSet (A.aligned u t) :=
  (measurableSet_eq_fun ((A.Frame u).mlabel.comp ((A.Frame u).vertical_meas t))
    (A.Frame u).mlabel).inter (measurableSet_eq_fun
    ((A.Frame u).mht.comp ((A.Frame u).vertical_meas t)) (A.Frame u).mht)

theorem aligned_trail (ht : 0 ≤ t) {a : (A.Frame u).Points} (ha : a ∈ A.aligned u t) :
    ∃ l, Trail u.val.1.1 u.val.1.2 (((A.Frame u).read a).1, ((A.Frame u).read a).2 + t)
      l ((A.Frame u).read ((A.Frame u).V.move t a)) ∧ ticks u.val.1.2 l = t := by
  have h := reversal_valid (n+1)
  have hx : ((A.Frame u).read a).1 ∈ base u.val.1.1 :=
    piece_subset_base h.1 (fun j ↦ (h.2.2 j).1) (A.layout u).pos _
      (Return.in_piece (A.Frame u) a)
  obtain ⟨l,q,hq⟩ := trail_exists (p := (((A.Frame u).read a).1, ((A.Frame u).read a).2 + t))
    (A.layout u).pos (A.min_roof u) A.reg.rich.pos hx (add_nonneg ((A.Frame u).ht_in a).1 ht)
  have he := A.flow_read u t a
  rw [flow,(A.Frame u).up,Trail.read (A.Frame u) hq] at he
  subst q
  refine ⟨l,hq,?_⟩
  have hh := hq.time
  change (A.Frame u).ht ((A.Frame u).V.move t a) + ticks u.val.1.2 l =
    (A.Frame u).ht a + t at hh
  rw [ha.2] at hh
  exact add_left_cancel hh

end Admitted
end PMix.Reversal.Atlas
