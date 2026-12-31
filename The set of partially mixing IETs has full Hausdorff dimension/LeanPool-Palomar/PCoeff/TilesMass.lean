module

public import PCoeff.TraverseReturn

/-! # Summing arbitrary measurable sets over successive tower pairs -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Tiles
def bad (p r : Rows (Fin k)) (y x : Fin k → ℝ) (G : Set ℝ) (i : Fin k) (n : ℕ) :=
  piece r.top x i ∩ (p.iet y)^[n] ⁻¹' G

def patch (p r : Rows (Fin k)) (y x : Fin k → ℝ) (G : Set ℝ) (i : Fin k) (n : ℕ) :=
  (p.iet y)^[n] '' bad p r y x G i n

theorem bad_meas (p : Rows (Fin k)) (y : Fin k → ℝ) (r : Rows (Fin k))
    (x : Fin k → ℝ) (hg : MeasurableSet G) (i : Fin k) (n : ℕ) :
    MeasurableSet (bad p r y x G i n) :=
  measurableSet_Ico.inter ((hg).preimage ((Order.measurable_iet p y).iterate n))

theorem floor_mass (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (hg : MeasurableSet G) (hn : n < (itinerary l i).length) :
    MeasurableSet (patch p r y x G i n) ∧
      μ.real (patch p r y x G i n) = volume.real (bad p r y x G i n) :=
  portion h hp hw hn hy inter_subset_left (bad_meas p y _ _ hg _ _)

theorem floor_sub (p r : Rows (Fin k)) (y x : Fin k → ℝ) (G : Set ℝ) (i : Fin k) (n : ℕ) :
    patch p r y x G i n ⊆ level p r y x i n := Set.image_mono inter_subset_left

def stack (p r : Rows (Fin k)) (l : List (Arrow (Fin k))) (y x : Fin k → ℝ) (G : Set ℝ) (i : Fin k) :=
  ⋃ n ∈ Finset.range (itinerary l i).length, patch p r y x G i n

theorem stack_mass (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (hg : MeasurableSet G) (i : Fin k) :
    MeasurableSet (stack p r l y x G i) ∧
      μ.real (stack p r l y x G i) =
        ∑ n ∈ Finset.range (itinerary l i).length, volume.real (bad p r y x G i n) := by
  have hh (n) (hn : n ∈ Finset.range (itinerary l i).length) :=
    floor_mass h hp hw hy hg (Finset.mem_range.mp hn)
  refine ⟨(Finset.range _).measurableSet_biUnion fun n hn ↦ (hh n hn).1,?_⟩
  rw [stack,measureReal_biUnion_finset _ (fun n hn ↦ (hh n hn).1)]
  · exact Finset.sum_congr rfl fun n hn ↦ (hh n hn).2
  intro a ha b hb hne
  exact (h.level_disjoint hp hw (i:=i) (j:=i) (Finset.mem_range.mp ha)
    (Finset.mem_range.mp hb) (by simpa using hne)).mono (floor_sub ..) (floor_sub ..)

theorem fail_stack (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hs : G ⊆ base y) :
    G = ⋃ i, stack p r l y x G i := by
  ext t
  constructor
  · intro ht
    obtain ⟨i,n,hn,a,ha,rfl⟩ := h.reach hp hw (hs ht)
    exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr
      ⟨n,Finset.mem_range.mpr hn,a,⟨ha,ht⟩,rfl⟩⟩
  intro ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  obtain ⟨n,_,a,ha,rfl⟩ := mem_iUnion₂.mp hi
  exact ha.2

theorem count (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (hs : G ⊆ base y) (hg : MeasurableSet G) :
    volume.real G = ∑ i, ∑ n ∈ Finset.range (itinerary l i).length,
      volume.real (bad p r y x G i n) := by
  have hn : volume.real G = μ.real (G) := by
    have hs : G ⊆ Ico (0:ℝ) 1 := by
      rw [← hy.2]
      exact hs
    rw [μ,measureReal_def,measureReal_def,Measure.restrict_apply (hg),
      inter_eq_self_of_subset_left hs]
  have hc := stack_mass h hp hw hy hg
  rw [hn]
  nth_rw 1 [fail_stack h hp hw hs]
  rw [measureReal_iUnion_fintype _ (fun i ↦ (hc i).1)]
  · exact Finset.sum_congr rfl fun i _ ↦ (hc i).2
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t ht hu
  obtain ⟨a,ha,h₁⟩ := mem_iUnion₂.mp ht
  obtain ⟨b,hb,h₂⟩ := mem_iUnion₂.mp hu
  have hd := h.level_disjoint hp hw (i:=i) (j:=j) (Finset.mem_range.mp ha)
    (Finset.mem_range.mp hb) (fun he ↦ hij (congrArg Prod.fst he))
  exact Set.disjoint_left.mp hd (floor_sub _ _ _ _ _ _ _ h₁) (floor_sub _ _ _ _ _ _ _ h₂)


end Tiles

end Traverse
end PMix.Fixed
