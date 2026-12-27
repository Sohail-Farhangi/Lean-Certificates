module
public import Revision.Minimal
public import Katznelson.SimpleTests

/-! Cyclic label and ordinary Bohr recurrence for the very same set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
open Tower FiniteRotation
variable [TwoSided G]
namespace Scheme
variable (C : Scheme G)

omit [TwoSided G] in
theorem bohr : Bohr C.chosen := by
  intro d _ ε hε x
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop d).and (C.small.eventually (gt_mem_nhds hε))).exists
  let y : Target k := fun i => if hi : i.val < d then x ⟨i.val,hi⟩ else 0
  obtain ⟨_,⟨r,hs,rfl⟩,ht⟩ := Tower.hit_simple (C.B k).hits y
  have hr : r ∈ C.chosen := mem_iUnion.mpr ⟨k,hs⟩
  refine ⟨r,hr,Nat.pos_of_ne_zero (by rintro rfl; exact C.away hr),fun i => ?_⟩
  apply lt_of_lt_of_le _ ((C.cost_le k).trans he.le)
  simpa [y,cost] using ht (i.castLE hk)

def count (p : C.X) : ZMod 4 :=
  ZMod.castHom (show 4 ∣ C.P.T 0 by rw [C.P.start]) (ZMod 4) (C.P.coord 0 p.1)

theorem count_step (p : C.X) (i : ℤ) :
    C.count (C.system i p) = i + C.count p := by
  simp only [count,system,Periods.move,map_add,map_intCast]

def label (p : C.X) : Fin 4 := ⟨(C.count p).val,ZMod.val_lt _⟩

omit [TwoSided G] in
theorem label_cont : Continuous C.label := by
  let f := ZMod.castHom (show 4 ∣ C.P.T 0 by rw [C.P.start]) (ZMod 4)
  exact (continuous_of_discreteTopology (f := fun u : ZMod (C.P.T 0) =>
    (⟨(f u).val,ZMod.val_lt _⟩ : Fin 4))).comp ((C.P.coord_cont 0).comp continuous_fst)

theorem cycles (p : C.X) (j : Fin 4) :
    ∃ i : Fin 4, C.label (C.system i.val p) = j := by
  let d : ZMod 4 := j.val - C.count p
  refine ⟨⟨d.val,ZMod.val_lt _⟩,Fin.ext ?_⟩
  change (C.count (C.system d.val p)).val = _
  rw [C.count_step,Int.cast_natCast,ZMod.natCast_zmod_val]
  unfold d
  rw [sub_add_cancel,ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]

theorem fixed (r : ℕ) (hr : r ∈ C.chosen) (p : C.X) : C.label (C.system r p) = C.label p := by
  apply Fin.ext
  change (C.count (C.system r p)).val = _
  rw [C.count_step,Int.cast_natCast,(ZMod.natCast_eq_zero_iff r 4).mpr (C.divides r hr),zero_add]
  rfl

end Scheme

end Katznelson.Drive
end
