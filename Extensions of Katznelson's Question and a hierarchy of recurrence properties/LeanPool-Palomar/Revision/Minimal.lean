module
public import Revision.Symmetry
public import Revision.Unique

/-! Right translations commute with the skew product. Their orbits, together with the action, give minimality. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable [TwoSided G]
namespace Scheme
variable (C : Scheme G)

theorem minimal : C.system.Minimal := by
  apply minimal_of_symmetry C.unique
  rintro U ho ⟨⟨b,v⟩,hu⟩ x
  obtain ⟨i,hi⟩ := C.P.minimal x.1 _
    (ho.preimage (continuous_id.prodMk (continuous_const (y:=v)))) ⟨b,hu⟩
  let a := (C.system i x).2⁻¹ * v
  let g (p : C.X) : C.X := (p.1,p.2*a)
  have hg : Continuous g := continuous_fst.prodMk (continuous_snd.mul continuous_const)
  have hs (t : ℤ) (p : C.X) : g (C.system t p) = C.system t (g p) := by
    exact Prod.ext rfl (mul_assoc _ _ _)
  refine ⟨g ∘ C.system i,hg.comp (C.system.cont i),fun j y => ?_,?_⟩
  · exact (congrArg g (C.system.commute i j y)).trans (hs j _)
  change ((C.system i x).1,(C.system i x).2*((C.system i x).2⁻¹*v)) ∈ U
  rw [mul_inv_cancel_left]
  exact hi

theorem short (i : Fin 4) (x : C.P.Base) :
    dist (C.limit i.val x) 1 ≤ C.e 0 := by
  have ht : |((i.val:ℤ):ℝ)| ≤ C.P.T 0 := by
    rw [C.P.start,Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact_mod_cast i.isLt.le
  rw [← C.Qstart (i.val:ℤ) x]
  exact C.near ht x

theorem target {r : ℕ} (hr : r ∈ C.chosen) (x : C.P.Base) :
    dist (C.limit r x) C.D.c ≤ C.e 0 := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hr
  have hl := ((C.B j).legal r hj).2.2
  have ht : |((r:ℤ):ℝ)| ≤ C.P.T (j+1) := by
    rw [Int.cast_natCast,abs_of_nonneg (by positivity),C.next,Block.period]
    exact_mod_cast hl.le.trans (Nat.le_mul_of_pos_left _ (by have := (C.B j).R.long; omega))
  exact (dist_triangle _ (C.Q (j+1) r x) _).trans
    ((add_le_add (C.near ht x) (C.stage_turn hj x)).trans
      (by rw [add_sub_cancel]; exact C.dec.antitone (Nat.zero_le _)))

end Scheme

end Katznelson.Drive
end
