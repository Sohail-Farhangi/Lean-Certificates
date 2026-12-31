module

public import PMix.OrbitChoice

/-! # Measurable graphs cannot carry mass on infinite stabilizer orbits -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory Function
open scoped Function
open scoped Classical ENNReal
variable {X Γ : Type*} [MeasurableSpace X] [MeasurableEq X] {g : Γ → X → X}
    {ν : Measure (X × X)} {f : X → X} {N : ℕ}


variable {i : ℕ → Fin N → Γ} {S : ℕ → Set X}

def copy (i : ℕ → Fin N → Γ) (g : Γ → X → X) (f : X → X)
    (S : ℕ → Set X) (j : Fin N) :=
    ⋃ n, above (S n) (g (i n j) ∘ f)

theorem copy_meas (hg : ∀ a, Measurable (g a)) (hf : Measurable f)
    (hs : ∀ n, MeasurableSet (S n)) (j : Fin N) :
    MeasurableSet (copy i g f S j) :=
  MeasurableSet.iUnion fun n ↦ above_meas (hs n) ((hg _).comp hf)

omit [MeasurableSpace X] [MeasurableEq X] in
theorem copy_disjoint (hd : Pairwise (Disjoint on S))
    (hi : ∀ n, S n ⊆ choiceSet g f (i n)) :
    Pairwise (Disjoint on copy i g f S) := by
  intro j k hjk
  refine Set.disjoint_left.mpr ?_
  intro p h h'
  obtain ⟨n,hx,hy⟩ := Set.mem_iUnion.mp h
  obtain ⟨m,hx',hy'⟩ := Set.mem_iUnion.mp h'
  obtain rfl : n = m := Classical.byContradiction fun hn ↦ Set.disjoint_left.mp (hd hn) hx hx'
  exact hjk ((hi n hx).2 (hy.symm.trans hy'))

theorem le_copy (hg : ∀ a, Measurable (g a)) (hf : Measurable f)
    (hp : ∀ a, MeasurePreserving (Prod.map (g a) (g a)) ν ν)
    (hs : ∀ n, MeasurableSet (S n)) (hd : Pairwise (Disjoint on S))
    (hi : ∀ n, S n ⊆ choiceSet g f (i n)) (j : Fin N) :
    ν (above (⋃ n, S n) f) ≤ ν (copy i g f S j) := by
  have hd' : Pairwise (Disjoint on fun n ↦ above (S n) (g (i n j) ∘ f)) :=
    fun _ _ h ↦ Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (hd h) hx.1 hy.1
  unfold copy
  rw [measure_iUnion hd' fun n ↦ above_meas (hs n) ((hg _).comp hf)]
  refine le_trans (measure_mono (t := ⋃ n, above (S n) f) ?_)
    ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n ↦ above_le hg hf hp (hs n) (hi n) j))
  rintro p ⟨hx,hy⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n,hn,hy⟩

end PMix.Sectors
