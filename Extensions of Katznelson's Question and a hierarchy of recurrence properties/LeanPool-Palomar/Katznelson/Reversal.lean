module
public import Katznelson.Tetrahedron
public import Katznelson.Strict

/-! Section 13. A continuous vector reversing on the forbidden steps,
together with a cycling counter, yields a four-translate binary witness. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Set MeasureTheory TopologicalSpace

variable {X : Type} [TopologicalSpace X] {T : System X} {R : Set ℕ}

structure Reversal (T : System X) (R : Set ℕ) where
  v : X → Vec
  c : X → Fin 4
  cv : Continuous v
  cc : Continuous c
  unit : ∀ x, UnitVec (v x)
  cycles : ∀ x j, ∃ i : Fin 4, c (T i.val x) = j
  fixed : ∀ r ∈ R, 0 < r → ∀ x, c (T r x) = c x
  slow : ∀ x (i : Fin 4), Near (v x) (v (T i.val x))
  flip : ∀ r ∈ R, 0 < r → ∀ x, Near (v (T r x)) (-v x)

namespace Reversal
variable (H : Reversal T R)
def g (x : X) := score (H.c x) (H.v x)

theorem continuous : Continuous H.g := by
  have hc : Continuous (fun p : Fin 4 × Vec => score p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr fun i => score_cont i
  exact hc.comp (H.cc.prodMk H.cv)

theorem covers (x : X) : ∃ i : Fin 4, 1/3 < H.g (T i.val x) := by
  obtain ⟨j,hj⟩ := tetrahedron (H.unit x)
  obtain ⟨i,hi⟩ := H.cycles x j
  refine ⟨i,?_⟩
  unfold g
  rw [hi]
  linarith [near_score j (H.slow x i)]

theorem forbids {t : ℝ} (ht : 1/5 < t) : ¬ T.Returns R {x | t < H.g x} := by
  rintro ⟨n,hn,hp,x,hx,hy⟩
  change t < score (H.c x) (H.v x) at hx
  change t < score (H.c (T n x)) (H.v (T n x)) at hy
  rw [H.fixed n hn hp x] at hy
  have he := near_score (H.c x) (H.flip n hn hp x)
  rw [score_neg] at he
  linarith

def restrict {A : Set X} (hi : T.Invariant A) : Reversal (T.Restricted A hi) R where
  v x := H.v x
  c x := H.c x
  cv := H.cv.comp continuous_subtype_val
  cc := H.cc.comp continuous_subtype_val
  unit x := H.unit x
  cycles x := H.cycles x
  fixed r hr hp x := H.fixed r hr hp x
  slow x := H.slow x
  flip r hr hp x := H.flip r hr hp x

variable [MeasurableSpace X] [BorelSpace X]

theorem threshold (μ : ProbabilityMeasure X) :
    ∃ t ∈ Ioo (1/5:ℝ) (1/3), (μ : Measure X) (frontier {x | t < H.g x}) = 0 := by
  have hc := Measure.countable_meas_level_set_pos (μ := (μ : Measure X)) H.continuous.measurable
  have hd := dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton)
    hc (fun r _ => dense_compl_singleton r)
  obtain ⟨t,ht,hs⟩ := hd.inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.mpr (by norm_num : (1:ℝ)/5 < 1/3))
  refine ⟨t,ht,?_⟩
  have hz : (μ : Measure X) {x | H.g x = t} = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt fun h => mem_iInter₂.mp hs t h (mem_singleton t))
  refine measure_mono_null ?_ hz
  intro x hx
  exact (show t = H.g x from frontier_lt_subset_eq continuous_const H.continuous hx).symm

include H in
theorem binary [CompactSpace X] [Nonempty X] [MetrizableSpace X]
    (hm : T.Minimal) (hu : ∃! μ, T.InvariantLaw μ)
    (h0 : 0 ∉ R) (h4 : ∀ r ∈ R, 4 ∣ r) (hb : Bohr R) :
    ∃ Y, FourWitness R Y := by
  obtain ⟨μ,_,he⟩ := hu
  obtain ⟨t,ht,hz⟩ := H.threshold μ
  refine four_from_open h0 h4 hb hm (isOpen_lt continuous_const H.continuous)
    ?_ (H.forbids ht.1) he hz
  intro x
  obtain ⟨i,hi⟩ := H.covers x
  exact ⟨i,ht.2.trans hi⟩

end Reversal
end Katznelson
end
