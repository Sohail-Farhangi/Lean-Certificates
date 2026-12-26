module
public import IET.ReturnFamily

/-! # A finite Kac identity for the forward sweep of an interval -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Return
noncomputable section
open Compress

variable {T : ℝ → ℝ} {l r : ℝ}

def visits (T : ℝ → ℝ) (J : Set ℝ) (n : ℕ) := {x | ∃ k < n, T^[k] x ∈ J}

def sweep (T : ℝ → ℝ) (J : Set ℝ) := {x | ∃ k : ℕ, T^[k] x ∈ J}

theorem visits_step (T : ℝ → ℝ) (J : Set ℝ) (n : ℕ) :
    visits T J (n+1) = J ∪ T ⁻¹' visits T J n := by
  ext x
  constructor
  · rintro ⟨_|k,hk,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, h⟩
  · rintro (hx|⟨k,hk,h⟩)
    · exact ⟨0,Nat.zero_lt_succ _, hx⟩
    · exact ⟨k+1,Nat.succ_lt_succ hk,h⟩

theorem visits_meas (ht : Measurable T) {J : Set ℝ} (hj : MeasurableSet J) (n : ℕ) :
    MeasurableSet (visits T J n) := by
  induction n with
  | zero => simp [visits]
  | succ n ih => rw [visits_step]; exact hj.union (ih.preimage ht)

theorem sweep_iUnion (T : ℝ → ℝ) (J : Set ℝ) : sweep T J = ⋃ n, visits T J n := by
  ext x
  simp only [sweep, visits, mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨k,hk⟩ => ⟨k+1,k,Nat.lt_succ_self _,hk⟩, fun ⟨_,k,_,hk⟩ => ⟨k,hk⟩⟩

namespace Family
variable (D : Family T l r)

theorem fresh (n : ℕ) :
    Ioo l r \ T ⁻¹' visits T (Ioo l r) n =ᵐ[uniform]
      ⋃ p ∈ D.pieces.filter (fun p => n < D.height p), cell p := by
  filter_upwards [D.cover] with x hx
  apply propext
  constructor
  · rintro ⟨hj,hv⟩
    obtain ⟨p,hp,hxp⟩ := hx hj
    have h := D.first p hp x hxp
    refine mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,?_⟩,hxp⟩
    by_contra! hn
    have hh := h.pos
    apply hv
    refine ⟨D.height p - 1, by omega, ?_⟩
    rw [← Function.iterate_succ_apply, show (D.height p - 1).succ = D.height p by omega]
    exact h.hit
  · intro hh
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hh
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    have h := D.first p hp x hxp
    refine ⟨h.start, ?_⟩
    rintro ⟨k,hk,hh⟩
    exact h.avoids (k+1) (by omega) (by omega) hh

theorem visits_area (ht : MeasurePreserving T uniform uniform) (n : ℕ) :
    uniform.real (visits T (Ioo l r) n) =
      ∑ p ∈ D.pieces, (min n (D.height p) : ℕ) * uniform.real (cell p) := by
  have := uniform_prob
  induction n with
  | zero => simp [visits]
  | succ n ih =>
    have hm := visits_meas ht.measurable (measurableSet_Ioo (a := l) (b := r)) n
    let V := T ⁻¹' visits T (Ioo l r) n
    have he : visits T (Ioo l r) (n+1) = (Ioo l r \ V) ∪ V := by
      rw [visits_step, sdiff_union_self]
    have hv : uniform.real V = uniform.real (visits T (Ioo l r) n) :=
      congrArg ENNReal.toReal (ht.measure_preimage hm.nullMeasurableSet)
    have hp : (↑(D.pieces.filter fun p => n < D.height p) : Set (ℝ × ℝ)).PairwiseDisjoint cell :=
      fun i hi j hj => D.disjoint (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
    rw [he, measureReal_union disjoint_sdiff_left (hm.preimage ht.measurable), hv, ih,
      show uniform.real (Ioo l r \ V) = uniform.real (⋃ p ∈ D.pieces.filter (fun p => n < D.height p), cell p) from
         congrArg ENNReal.toReal (measure_congr (D.fresh n)),
      measureReal_biUnion_finset (μ := uniform) hp (fun _ _ => measurableSet_Ioo), Finset.sum_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hh : n < D.height p
    · rw [ite_eq_left hh, min_eq_left hh.le, min_eq_left hh, Nat.cast_succ]
      ring
    · have h := le_of_not_gt hh
      rw [ite_eq_right hh, zero_add, min_eq_right h, min_eq_right (by omega)]


theorem total_area (ht : MeasurePreserving T uniform uniform) :
    uniform.real (sweep T (Ioo l r)) = ∑ p ∈ D.pieces, D.height p * uniform.real (cell p) := by
  have := uniform_prob
  have hm : Monotone (visits T (Ioo l r)) := by
    rintro i j hij x ⟨k,hk,he⟩
    exact ⟨k,hk.trans_le hij,he⟩
  rw [sweep_iUnion]
  have hc := (ENNReal.tendsto_toReal (measure_ne_top uniform _)).comp
    (tendsto_measure_iUnion_atTop hm)
  apply tendsto_nhds_unique hc
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (D.pieces.sup D.height)] with n hn
  change _ = uniform.real (visits T (Ioo l r) n)
  rw [D.visits_area ht]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [min_eq_right ((Finset.le_sup hp).trans hn)]

end Family
end
end IET.Return
