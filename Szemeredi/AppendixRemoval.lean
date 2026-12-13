module

public import Szemeredi.AppendixTransfer

/-!
# Positivity of the partite simplex removal modulus

Enlarge the moving event at each proper face.  The balanced packing
law has *equal* face marginals, so the ordinary support transfer theorem
applies on the entire enlarged hierarchy.  No finitary removal estimate
is used here.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasurableSpace Filter Szemeredi.Seeds Szemeredi.Seeds.Table
open Szemeredi.Graph (Face opposite)
open scoped Topology
namespace Szemeredi.Simplex

variable {k : ℕ} {I : Type}

theorem support_limit (p : Ultrafilter I)
    (E : I → Fin (k+1) → Set (Cube k)) (ν : I → ProbabilityMeasure (Cube k))
    (hm : ∀ s i, MeasurableSet[localField (factor k) (off i)] (E s i))
    (hν : ∀ s i D, MeasurableSet[localField (factor k) (off i)] D →
      (ν s : Measure _) D = uniforms k D)
    {a b : ℝ} (hb : 0 < b)
    (hw : ∀ s, b ≤ (ν s : Measure _).real (⋂ i, E s i))
    (ht : Tendsto (fun s => (uniforms k).real (⋂ i, E s i)) (p : Filter I) (𝓝 a)) :
    0 < a := by
  let X : Fin (k+1) → Obs I (Cube k) := fun i =>
    ⟨fun s => E s i,fun s => localField_le _ Independent.factor_le _ _ (hm s i)⟩
  have hX (i) : X i ∈ (hierarchy k).observations (opposite i) := by
    intro s
    rw [field_opposite]
    exact hm s i
  obtain ⟨L,hL,_,hr⟩ := enlargement (hierarchy k) (fun _ => ∅) (fun _ => countable_empty)
    (Set.countable_range X)
  have hx (i) := hL (mem_range_self i)
  let A := fun i => event L.coord (X i)
  have hA (i) : MeasurableSet[L.node (hierarchy k) (opposite i)] (A i) :=
    event_meas L.coord ⟨hx i,hX i⟩
  have hc : IsClopen (⋂ i, A i) := isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {true}).preimage (L.continuous_coord (X i))
  have he (s) : L.encode s ⁻¹' (⋂ i, A i) = ⋂ i, E s i := by
    rw [preimage_iInter]
    refine iInter_congr fun i => ?_
    change {x | (L.coord (X i) ∘ L.encode s) x = true} = E s i
    rw [L.coord_encode (hx i)]
    exact event_readBit _ _
  have hp : 0 < (L.movingLaw ν p : Measure _).real (⋂ i, A i) := by
    refine hb.trans_le (ge_of_tendsto (L.moving_clopen_tendsto ν p hc) ?_)
    exact Eventually.of_forall fun s => by rw [he]; exact hw s
  have hs := moving_support L p ν (hr p) (fun i s => hν s i) A hA
    (ENNReal.toReal_pos_iff.mp hp).1
  have he' : (L.law (refLaw k) p : Measure _).real (⋂ i, A i) = a :=
    tendsto_nhds_unique (L.clopen_tendsto (refLaw k) p hc)
      (ht.congr' (Eventually.of_forall fun s => congrArg (uniforms k).real (he s).symm))
  rw [← he']
  exact ENNReal.toReal_pos hs.ne' (measure_ne_top _ _)

theorem packing_limit (H : I → Graph k) {u : ℝ} (hu : 0 < u) (hd : ∀ s, u ≤ d (H s))
    (p : Ultrafilter I) {a : ℝ}
    (ht : Tendsto (fun s => t (H s)) (p : Filter I) (𝓝 a)) : 0 < a := by
  choose E ν hm he hT hW using fun s => weighted_model (H s)
  apply support_limit p E ν hm he (b := u / ((k:ℝ)+1) / 2^(k+1)) (by positivity)
  · intro s
    exact le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (hd s) (by positivity)) (by positivity)) (hW s)
  exact ht.congr' (Eventually.of_forall fun s => (hT s).symm)

/-- Partite simplex removal, for every uniformity and all positive thresholds
in the feasible range. -/
theorem removal_pos {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) : 0 < removal k u := by
  let T := {z | ∃ H : Graph k, u ≤ d H ∧ t H = z}
  have hn : T.Nonempty := ⟨_,unitGraph k,hu'.trans (unit_cost k).ge,rfl⟩
  have h (s : ℕ) : ∃ H : Graph k, u ≤ d H ∧ t H < removal k u + 1/((s:ℝ)+1) := by
    obtain ⟨_,⟨H,hd,rfl⟩,ht⟩ := exists_lt_of_csInf_lt hn
      (show sInf T < removal k u + 1/((s:ℝ)+1) from lt_add_of_pos_right _ (by positivity))
    exact ⟨H,hd,ht⟩
  choose H hd ht using h
  have hlim : Tendsto (fun s => t (H s)) atTop (𝓝 (removal k u)) := by
    have ha : Tendsto (fun s : ℕ => removal k u + 1/((s:ℝ)+1)) atTop (𝓝 (removal k u)) := by
      simpa using (tendsto_const_nhds (x := removal k u)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hb : BddBelow T := ⟨0,by rintro _ ⟨G,_,rfl⟩; exact t_nonneg G⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun s => csInf_le hb ⟨H s,hd s,rfl⟩) (fun s => (ht s).le)
  exact packing_limit H hu hd (Ultrafilter.of atTop) (hlim.mono_left (Ultrafilter.of_le _))

theorem removal_bound_pos {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    0 < δ / (2-δ) * removal k (δ/2) :=
  mul_pos (div_pos hδ (by linarith)) (removal_pos (by linarith) (by linarith))

theorem envelope_pos {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) : 0 < envelope k δ :=
  (removal_bound_pos hδ hδ').trans_le (basic_bound hδ hδ')

end Szemeredi.Simplex
