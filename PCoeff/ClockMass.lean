module

public import PCoeff.ClockPortion
public import PCoeff.ClockOffset

/-! # Summing through all floors without overlap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}


def column (p : Rows (Fin k)) (y : Fin k → ℝ) (l : List (Arrow (Fin k))) (i : Fin k)
    (S : Set ℝ) := ⋃ m ∈ range (itinerary l i).length, (p.iet y)^[m] '' S

variable {S : Set ℝ}

theorem column_mass (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x) (hy : Normalized y)
    (hs : S ⊆ piece r.top x i) (hmS : MeasurableSet S) :
    MeasurableSet (column p y l i S) ∧ μ.real (column p y l i S) = tick l i * volume.real S := by
  have hf (m : ℕ) (hm : m ∈ range (itinerary l i).length) :=
    portion h hp hw (mem_range.mp hm) hy hs hmS
  refine ⟨(Finset.range _).measurableSet_biUnion fun m hm ↦ (hf m hm).1,?_⟩
  rw [column,measureReal_biUnion_finset _ (fun m hm ↦ (hf m hm).1),tick_eq]
  · rw [sum_congr rfl (fun m hm ↦ (hf m hm).2),sum_const,card_range,nsmul_eq_mul]
  intro m hm n hn hmn
  exact (h.level_disjoint hp hw (i:=i) (j:=i) (mem_range.mp hm) (mem_range.mp hn)
    (by simpa using hmn)).mono (Set.image_mono hs) (Set.image_mono hs)

def size (E : Fin k → Set ℝ) : Fin k → ℝ := fun i ↦ volume.real (E i)

theorem towers_mass (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x) (hy : Normalized y)
    {E : Fin k → Set ℝ} (hs : ∀ i, E i ⊆ piece r.top x i) (hm : ∀ i, MeasurableSet (E i)) :
    μ.real (⋃ i, column p y l i (E i)) = tick l ⬝ᵥ size E := by
  have hc := fun i ↦ column_mass h hp hw hy (hs i) (hm i)
  rw [measureReal_iUnion_fintype _ (fun i ↦ (hc i).1)]
  · exact Finset.sum_congr rfl fun i _ ↦ (hc i).2
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  obtain ⟨m,hm,ht⟩ := Set.mem_iUnion₂.mp hi
  obtain ⟨n,hn,hu⟩ := Set.mem_iUnion₂.mp hj
  have hd := h.level_disjoint hp hw (i:=i) (j:=j) (mem_range.mp hm) (mem_range.mp hn)
    (fun h ↦ hij (congrArg Prod.fst h))
  exact Set.disjoint_left.mp hd (Set.image_mono (hs i) ht) (Set.image_mono (hs j) hu)

end Clock

end PMix.Fixed
