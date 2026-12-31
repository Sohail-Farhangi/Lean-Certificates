module

public import PMix.TraceCount
public import PMix.TraceMarks

/-! # A countable catalogue of bounded vertical orbit segments -/
@[expose] public section
noncomputable section
namespace PMix.Trace
open Set MeasureTheory Filter
open scoped Topology

variable {X ι α : Type*} {G : ι → ℝ → α} {F : X → ℝ → α} {h : X → ℝ}

def Fits (G : ι → ℝ → α) (F : X → ℝ → α) (h : X → ℝ) (x : X) :=
  ∀ a b, ∃ i, ∀ t ∈ Icc a b, F x (t - h x) = G i t

def offsets (G : ι → ℝ → α) := ⋃ i, ⋃ j, shifts (G i) (G j)

theorem offsets_countable [Countable ι] (G : ι → ℝ → α) : (offsets G).Countable :=
  countable_iUnion fun _ ↦ countable_iUnion fun _ ↦ shifts_countable _ _

theorem fit_shift {x y : X} (hx : Fits G F h x) (hy : Fits G F h y)
    (he : F x = F y) {a b c : ℚ} (hc : Change (fun t ↦ F x (t-h x)) a b c) :
    h y - h x ∈ offsets G := by
  let d := h y - h x
  obtain ⟨i,hi⟩ := hx a c
  obtain ⟨j,hj⟩ := hy (a+d) (c+d)
  refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,
    mem_iUnion.mpr ⟨c,⟨hc.1,hc.2.1,?_⟩,?_⟩⟩⟩⟩⟩
  · intro t ht
    rw [← hi a ⟨le_rfl,(hc.1.trans hc.2.1).le⟩,← hi t ⟨hc.1.le.trans ht.1,ht.2⟩]
    exact hc.2.2 t ht
  intro t ht
  have hv : t+d ∈ Icc (a+d) (c+d) := ⟨add_le_add_left ht.1 _,add_le_add_left ht.2 _⟩
  rw [← hi _ ht,← hj _ hv,he]
  congr 1
  unfold d
  ring

variable [TopologicalSpace α] [T1Space α]

theorem same {x y : X} (hx : Fits G F h x) (hy : Fits G F h y)
    (he : F x = F y) (hc : Continuous (F x))
    {s t : ℝ} (hst : s < t) (ha : F x s ≠ F x t) : h y - h x ∈ offsets G := by
  obtain ⟨a,b,c,hh⟩ := rational_marks (hc.comp (continuous_id.sub (continuous_const
    (y := h x)))) (add_lt_add_left hst (h x)) (by simpa using ha)
  exact fit_shift hx hy he hh

end PMix.Trace
