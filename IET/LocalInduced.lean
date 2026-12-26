module

public import IET.LocalLayout
public import IET.ChartBase

/-!
# Completing the observed branches to the actual return exchange

The chart approximation only gives compact interior branches. For each
approximating base we use its genuine first return on the full normalized
interval. Uniqueness of the first return then verifies agreement on the
specified branches, regardless of any other cuts of the induced map.
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set IET.Compress IET.Return
open scoped Topology

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {L : Layout ι}
  {r : ι → ℝ} {ε : ℝ}

def sampleLayout (h : IntervalModel 0 1 uniform T) {b : ℝ} (V : Sample T ι b) : Layout ι where
  x := V.x
  y := V.y
  w := V.width
  pos := V.width_pos
  sum := V.sum
  domain := V.domain
  target := V.target
  disjoint := fun _ _ => V.disjoint
  disjoint_image := fun _ _ => V.disjoint_image h

theorem Base.coord_inj (B : Base) : Function.Injective B.coord := by
  intro z z' he
  exact mul_left_cancel₀ B.pos.ne' (add_left_cancel he)

theorem Base.return_map (B : Base) (h : IntervalModel 0 1 uniform T)
    (ho : Ordinary 0 1 T) :
    ∃ R : ℝ → ℝ, MeasurePreserving R uniform uniform ∧
      ∀ᵐ z ∂uniform, ∃ k : ℕ, First 0 1 T B.J (B.coord z) k ∧
        T^[k] (B.coord z) = B.coord (R z) := by
  classical
  obtain ⟨_,hD⟩ := families h ho
  obtain ⟨D,_⟩ := hD B.u (B.u+B.a) (Ioo_subset_Ioo B.lo B.hi)
  let V : Sample T ↥D.pieces 0 :=
    ⟨B.u, B.u+B.a, B.lo, B.hi, lt_add_of_pos_right _ B.pos, D, Equiv.refl _,
      fun _ _ => mul_nonneg (by linarith [B.pos]) (Nat.cast_nonneg _)⟩
  let K := sampleLayout h V
  have he : V.coord = B.coord := by
    funext y
    simp [Sample.coord, V, Sample.size, Base.coord]
  refine ⟨K.map, K.preserves, ?_⟩
  filter_upwards [K.cover] with z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have hh : V.coord z ∈ cell (V.pair i) := (V.coord_mem i z).mpr hi
  refine ⟨V.height i, ?_, ?_⟩
  · rw [← he]
    exact V.D.first _ (V.mem i) _ hh
  · rw [← he, K.on_src hi]
    exact V.translation i hi

theorem Approx.return_map (A : Approx T L r ε)
    (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T) :
    ∃ R : ℝ → ℝ, MeasurePreserving R uniform uniform ∧
      ∀ᵐ z ∂uniform, ∀ i, z ∈ L.core i ε → R z = z + A.d i := by
  obtain ⟨R, hR, he⟩ := A.B.return_map h ho
  refine ⟨R,hR,?_⟩
  filter_upwards [he] with z hz i hi
  obtain ⟨k,hk,ht⟩ := hz
  have h' := (A.good i).first _ hi
  rw [hk.unique h'] at ht
  exact A.B.coord_inj (ht.symm.trans ((A.good i).shift _ hi))

theorem Layout.core_src_sub (L : Layout ι) (i : ι) (hε : 0 ≤ ε) :
    L.core i ε ⊆ L.src i :=
  Ioo_subset_Ioo (le_add_of_nonneg_right hε) (sub_le_self _ hε)

theorem Layout.cores_exhaust (L : Layout ι) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) {z : ℝ} {i : ι} (hz : z ∈ L.src i)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 z)) :
    ∀ᶠ n in atTop, a n ∈ L.core i (e n) := by
  have hl := (he.const_add (L.x i)).eventually_lt ha (by simpa using hz.1)
  have hr := ha.eventually_lt (he.const_sub (L.x i + L.w i)) (by simpa using hz.2)
  exact hl.and hr

theorem Layout.core_limit (L : Layout ι) {e : ℕ → ℝ}
    (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (i : ι) :
    ∀ᵐ z ∂uniform, ∀ᶠ n in atTop, z ∈ L.core i (e n) ↔ z ∈ L.src i := by
  apply Eventually.of_forall
  intro z
  by_cases hz : z ∈ L.src i
  · filter_upwards [L.cores_exhaust he hz (a := fun _ => z) tendsto_const_nhds]
      with n hn using iff_of_true hn hz
  · exact Eventually.of_forall fun n => iff_of_false (fun h => hz (L.core_src_sub i (hp n).le h)) hz

def Layout.good (L : Layout ι) (ε : ℝ) := ⋃ i, L.core i ε

theorem Layout.good_meas (L : Layout ι) (ε : ℝ) : MeasurableSet (L.good ε) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioo

theorem Layout.good_sub (L : Layout ι) (hε : 0 ≤ ε) : L.good ε ⊆ Ioo (0 : ℝ) 1 :=
  iUnion_subset fun i => (L.core_src_sub i hε).trans (L.src_sub i)

variable {e : ℕ → ℝ} (V : ∀ n, Approx T L r (e n))

/-- Completion and convergence of the return exchanges. Taking the
preimage of the full good region loses asymptotically no points. -/
theorem approximate_returns (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T)
    (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) :
    ∃ R : ℕ → ℝ → ℝ, (∀ n, MeasurePreserving (R n) uniform uniform) ∧
      (∀ n, ∀ᵐ z ∂uniform, ∀ i, z ∈ L.core i (e n) → R n z = z + (V n).d i) ∧
      (∀ᵐ z ∂uniform, Tendsto (fun n => R n z) atTop (𝓝 (L.map z))) ∧
      (∀ i, ∀ᵐ z ∂uniform, ∀ᶠ n in atTop,
        z ∈ L.core i (e n) ∩ R n ⁻¹' L.good (e n) ↔ z ∈ L.src i) := by
  choose R hR h₁ using fun n => (V n).return_map h ho
  have ht : ∀ᵐ z ∂uniform, Tendsto (fun n => R n z) atTop (𝓝 (L.map z)) := by
    filter_upwards [L.cover, ae_all_iff.mpr h₁] with z hz hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hd : Tendsto (fun n => (V n).d i) atTop (𝓝 (L.y i - L.x i)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (V n).horiz i) he
    rw [L.on_src hi]
    refine (hd.const_add z).congr' ?_
    filter_upwards [L.cores_exhaust he hi (a := fun _ => z) tendsto_const_nhds]
      with n hn using (hm n i hn).symm
  refine ⟨R,hR,h₁,ht,?_⟩
  intro i
  filter_upwards [L.core_limit hp he i, ht, L.preserves.quasiMeasurePreserving.ae L.cover]
    with z h₂ hz h₃
  obtain ⟨j,hj⟩ := mem_iUnion.mp h₃
  filter_upwards [h₂, L.cores_exhaust he hj hz] with n hn hm
  exact ⟨fun hh => hn.mp hh.1, fun h' => ⟨hn.mpr h', mem_iUnion.mpr ⟨j,hm⟩⟩⟩

end IET.Chart

end
