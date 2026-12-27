module
public import Revision.JDevice

/-! The relative distance is equivariant and independent of the chosen lift. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [Fact (Drive.Distal T)]
namespace Kin
variable (A : Kin T)

namespace Device
variable {A} (D : A.Device)

open scoped Classical
def price (p q : E T) := if h : A.r (p.val D.o) (q.val D.o)
  then D.weight ⟨p⁻¹*q,(A.loop_iff _ _ _).mpr h⟩ else 0
variable (h : T.Minimal)
include h
def lift (x : X) : E T := (ellis_onto h D.o x).choose
theorem lift_spec (x : X) : (D.lift h x).val D.o = x := (ellis_onto h D.o x).choose_spec
def costAt (x y : X) := D.price (D.lift h x) (D.lift h y)

theorem canonical (p q : E T) :
    D.costAt h (p.val D.o) (q.val D.o) = D.price p q := by
  unfold costAt price
  split_ifs with ha hb hb
  · exact D.compare _ _ _ _ ha (D.lift_spec h _) (D.lift_spec h _) hb
  · simp only [D.lift_spec h] at ha; contradiction
  · simp only [D.lift_spec h] at ha; contradiction
  · rfl

theorem isom (i : ℤ) (x y : X) : D.costAt h (T i x) (T i y) = D.costAt h x y := by
  obtain ⟨p,rfl⟩ := ellis_onto h D.o x
  obtain ⟨q,rfl⟩ := ellis_onto h D.o y
  change D.costAt h ((Hull.step T i*p).val D.o) ((Hull.step T i*q).val D.o) =
    D.costAt h (p.val D.o) (q.val D.o)
  rw [D.canonical,D.canonical]
  unfold price
  have eh : A.r ((Hull.step T i*p).val D.o) ((Hull.step T i*q).val D.o) ↔
      A.r (p.val D.o) (q.val D.o) := A.transport_iff (Hull.step T i) (p.val D.o) (q.val D.o)
  split_ifs with ha hb hb
  · congr 1
    apply Subtype.ext
    simp [mul_assoc]
  · exact (hb (eh.mp ha)).elim
  · exact (ha (eh.mpr hb)).elim
  · rfl

end Device

end Kin

end Katznelson.Hull
end
