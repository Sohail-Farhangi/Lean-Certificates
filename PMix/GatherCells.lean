module

public import PMix.ChainGap

/-! # An upper approximation of a compact set by a tower name -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical Topology
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


def meets (p : ℕ) (K : Set ℝ) (I : Fin (n+2)) :=
  (range (P.clock p I)).filter (fun u ↦ ((P.level p).floorSet I u ∩ K).Nonempty)

def gather (p : ℕ) (K : Set ℝ) := ⋃ I, ⋃ u ∈ P.meets p K I, (P.level p).floorSet I u

theorem gather_meas (p : ℕ) (K : Set ℝ) : MeasurableSet (P.gather p K) :=
  MeasurableSet.iUnion fun _ ↦ Finset.measurableSet_biUnion _ fun _ hu ↦
    (P.level p).floor_meas (mem_range.mp (mem_filter.mp hu).1)

theorem gather_inside (p : ℕ) (K : Set ℝ) : P.gather p K ⊆ Set.Ico 0 1 := by
  refine Set.iUnion_subset fun I ↦ Set.iUnion₂_subset fun u _ ↦ ?_
  have hh := (P.level p).path.level_base (even_valid _) (P.level p).cut I u
  rwa [base,P.norm.2] at hh

theorem gather_covers (p : ℕ) (K : Set ℝ) : K ∩ Set.Ico 0 1 ⊆ P.gather p K := by
  rintro t ⟨hk,ht⟩
  have ht' : t ∈ base x := by rwa [base,P.norm.2]
  obtain ⟨J,v,hv,hy⟩ := (P.level p).path.reach (even_valid _) (P.level p).cut ht'
  exact Set.mem_iUnion.mpr ⟨J,Set.mem_iUnion₂.mpr ⟨v,
    mem_filter.mpr ⟨mem_range.mpr hv,t,hy,hk⟩,hy⟩⟩

theorem gather_name (p : ℕ) (K : Set ℝ) : (P.level p).Names (flag (P.gather p K)) := by
  intro I u hu y hy z hz
  have hm : ∀ b ∈ (P.level p).floorSet I u, b ∈ P.gather p K ↔ u ∈ P.meets p K I := by
    intro b hb
    constructor
    · intro he
      obtain ⟨J,hj⟩ := Set.mem_iUnion.mp he
      obtain ⟨v,hv,hb'⟩ := Set.mem_iUnion₂.mp hj
      have ht := mem_range.mp (mem_filter.mp hv).1
      obtain ⟨rfl,rfl⟩ := P.parts.unique p I u J v hu ht b hb hb'
      exact hv
    exact fun h ↦ Set.mem_iUnion.mpr ⟨I,Set.mem_iUnion₂.mpr ⟨u,h,hb⟩⟩
  simp only [flag,Set.indicator,hm y hy,hm z hz]

theorem gather_near {r : ℝ} (hp : P.mesh p < r) (K : Set ℝ) :
    P.gather p K ⊆ Metric.thickening r K := by
  intro y hy
  obtain ⟨I,hi⟩ := Set.mem_iUnion.mp hy
  obtain ⟨v,hv,hy'⟩ := Set.mem_iUnion₂.mp hi
  obtain ⟨hv,⟨t,ht,ht'⟩⟩ := mem_filter.mp hv
  let tiles := (P.level p).tiles P.norm K (c:=0) (fun _ _ _ ↦ by
    rw [zero_mul]; exact measureReal_nonneg)
  exact Metric.mem_thickening_iff.mpr ⟨t,ht',(tiles.diam ⟨I,v,mem_range.mp hv⟩
    y hy' t ht).trans_lt hp⟩

end PMix.Reversal.Chain
