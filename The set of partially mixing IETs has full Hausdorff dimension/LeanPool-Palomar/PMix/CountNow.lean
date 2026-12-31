module

public import PMix.CountStable
public import PMix.ProbeBreak
public import PMix.TrailTimes

/-! # Canonical signed counts over a finite suspension -/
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



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


def tallyNow (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) (p : Plane) :=
  Twist.first (U.rAt ω j) (p.2 + (U.scaleAt ω j)⁻¹*k - (actualFlow U ω j k p).2)

include A in
theorem mtallyNow (j k : ℕ) : Measurable (tallyNow U ω j k) :=
  (mfirst _).comp ((measurable_snd.add measurable_const).sub (A.mactualFlow j k).snd)

include A in
theorem ticks_now {j k : ℕ} {q : Plane} {l : List (Fin (n+2))}
    (hy : 0 ≤ p.2)
    (h : Trail (U.wAt ω j) (U.rAt ω j) (p.1,p.2+(U.scaleAt ω j)⁻¹*k) l q) :
    coord (U.rAt ω j) (tally l) = p.2+(U.scaleAt ω j)⁻¹*k - (actualFlow U ω j k p).2 := by
  have hc : actualFlow U ω j k p = q := by
    unfold actualFlow
    rw [← source_shift p.1 (A.scale_pos j) hy k]
    exact (U.stage ω j).scan_trail (U.family.normalized ω) (A.scale_pos j) h
  rw [hc,eq_sub_iff_add_eq,add_comm]
  have he := h.time
  rw [ticks_tally] at he
  exact he

include A in
theorem tallyNow_spec {j : ℕ} (k : ℕ) (hp : p ∈ domain (U.wAt ω j) (U.rAt ω j)) :
    coord (U.rAt ω j) (tallyNow U ω j k p) =
      p.2+(U.scaleAt ω j)⁻¹*k - (actualFlow U ω j k p).2 := by
  obtain ⟨i,hi,hy⟩ := hp
  have hw (a) : 0 < U.wAt ω j a := mul_pos (A.scale_pos _) ((U.stage ω j).positive a)
  have hr (a) : δ ≤ U.rAt ω j a := by
    change δ ≤ (U.scaleAt ω j)⁻¹ * U.roofAt ω j a
    rw [le_inv_mul_iff₀ (A.scale_pos _),mul_comm]
    exact (A.reg.at_height _).spread _
  have h := reversal_valid (n+1)
  have hx : p.1 ∈ base (U.wAt ω j) :=
    piece_subset_base h.1 (fun a ↦ (h.2.2 a).1) hw i hi
  obtain ⟨l,q,hq⟩ := trail_exists (p := (p.1,p.2+(U.scaleAt ω j)⁻¹*k)) hw hr A.reg.rich.pos
    hx (add_nonneg hy.1 (mul_nonneg (inv_nonneg.mpr (A.scale_pos j).le) (Nat.cast_nonneg _)))
  exact first_spec ⟨_,A.ticks_now hy.1 hq⟩

end Admitted
end PMix.Reversal.Atlas
