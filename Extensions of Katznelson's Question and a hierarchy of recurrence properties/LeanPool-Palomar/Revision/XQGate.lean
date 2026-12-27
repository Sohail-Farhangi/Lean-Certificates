module
public import Revision.XQTop
public import Revision.XQAffine

/-! Targets after switching the base to a maximal-degree pivot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W A : Set X}
    {F P : Finset Pol} {k : ℤ} {b : Pol} {x : X}

def gate (T : System X) (F : Finset Pol) (k : ℤ) (b : Pol) (V : Pol → Set X) (A : Set X) (q : Pol) :=
  if q + bend b k ∈ below F 1 then T ((q+bend b k).eval k) ⁻¹' V (q+bend b k) else A

theorem gate_low (hb : 1 < b.natDegree) {q : Pol} (hq : q.natDegree ≤ b.natDegree - 1) :
    gate T F k b V A q = A := by
  rw [gate,ite_eq_right]
  intro he
  have ht := (lower.mp he).2
  have hl : q.natDegree < (bend b k).natDegree := by rw [bend_degree]; omega
  rw [add_comm,natDegree_add_eq_left_of_natDegree_lt hl,bend_degree] at ht
  omega

theorem gate_home (hb : 1 < b.natDegree) : gate T F k b V A 0 = A :=
  gate_low hb (by simp)

theorem gate_origin (h : Proper F) :
    gate T F k b V A (bend 0 k - bend b k) = A := by
  have he : (0 : Pol) ∉ F := fun h0 => h.2 _ h0 rfl
  simp [gate,below,bend,he]

theorem gate_high {p : Pol} (hp : 1 < p.natDegree) :
    gate T F k b V A (bend p k - bend b k) = A := by
  simp [gate,lower,bend_degree,hp.not_ge]

theorem gate_linear (h : Proper F) {p : Pol} (hp : p ∈ F) (hl : p.natDegree ≤ 1) :
    gate T F k b V A (bend p k - bend b k) = T (p.eval k) ⁻¹' V p := by
  simp only [gate,sub_add_cancel,bend_linear (h.1 _ hp) hl,ite_eq_left (lower.mpr ⟨hp,hl⟩)]


end Katznelson.Progression
end
