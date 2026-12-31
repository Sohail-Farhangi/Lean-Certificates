module

public import PCoeff.FirstTail

/-! # Stopping paths of bounded height -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}


def gates (p r : Rows (Fin k)) (W : List (Arrow (Fin k))) (B : ℝ) :=
  {v : List (Arrow (Fin k)) | Walk p v r ∧ (∀ i, final (v++W) 1 i ≤ B) ∧
    ∀ w, Walk p w r → ∀ t, v++W = w++W++t → v.length ≤ w.length}

theorem gate_exists (hW : Walk r W r) (hx : x ∈ visible r W B p 1) :
    ∃ v ∈ gates p r W B, x ∈ raw (v++W) := by
  classical
  let P := fun n ↦ ∃ v, Walk p v r ∧ x ∈ raw (v++W) ∧
    (∀ i, final (v++W) 1 i ≤ B) ∧ v.length = n
  obtain ⟨l,hl,hx,hb⟩ := hx
  have hn : ∃ n, P n := ⟨_,l,hl,hx,hb,rfl⟩
  obtain ⟨v,hv,hy,hb,he⟩ := Nat.find_spec hn
  refine ⟨v,⟨hv,hb,?_⟩,hy⟩
  intro w hw t ht
  have h := hv.append hW
  rw [ht] at h hy hb
  rw [he]
  exact Nat.find_min' hn ⟨w,hw,((hw.append hW).after h).raw_prefix hy,
    fun i ↦ (final_prefix _ t i).trans (hb i),rfl⟩

theorem gates_unique (hW : Walk r W r) (hv : v ∈ gates p r W B)
    (hw : w ∈ gates p r W B) (hx : x ∈ raw (v++W)) (hy : x ∈ raw (w++W))
    (hl : v.length ≤ w.length) : v = w := by
  obtain ⟨t,ht,_⟩ := (hv.1.append hW).raw_rest (hw.1.append hW) hx hy
    (by simp only [List.length_append]; omega)
  have hle := hw.2.2 v hv.1 t ht
  have hm := congrArg List.length ht
  simp only [List.length_append] at hm
  have hn : t = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hn,List.append_nil] at ht
  exact (List.append_cancel_right ht).symm

theorem gates_sep (hW : Walk r W r) (hv : v ∈ gates p r W B)
    (hw : w ∈ gates p r W B) (he : v ≠ w) :
    Disjoint (raw (v++W)) (raw (w++W)) := by
  apply Set.disjoint_left.mpr
  intro z hz hy
  rcases le_total v.length w.length with h|h
  · exact he (gates_unique hW hv hw hz hy h)
  exact he (gates_unique hW hw hv hy hz h).symm

end Speed

end PMix.Fixed
