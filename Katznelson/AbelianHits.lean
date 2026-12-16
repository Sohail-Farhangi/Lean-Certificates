module
public import Katznelson.SecondDifference
public import Katznelson.PowerTest

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

open Paper Rotations
variable {Z : Type} [TopologicalSpace Z] [AddCommGroup Z] [IsTopologicalAddGroup Z]

theorem tiny {U : Set Z} (ho : IsOpen U) (hz : 0 ∈ U) :
    ∃ V : Set Z, IsOpen V ∧ 0 ∈ V ∧ ∀ x ∈ V, ∀ y ∈ V, y-x ∈ U := by
  have h := (continuous_snd.sub continuous_fst : Continuous (fun p : Z × Z => p.2-p.1))
  obtain ⟨A,ha,B,hb,hs⟩ := mem_nhds_prod_iff.mp
    (h.continuousAt (x := ((0:Z),0)) (ho.mem_nhds (by simpa)))
  exact ⟨interior (A ∩ B),isOpen_interior,mem_interior_iff_mem_nhds.mpr (inter_mem ha hb),
    fun x hx y hy => hs (a := (x,y)) ⟨(interior_subset hx).1,(interior_subset hy).2⟩⟩

theorem dense_hits [CompactSpace Z] {R : Set ℕ} (h : Bohr R)
    (a : Z) (hd : DenseRange (fun j : ℤ => j • a))
    {U : Set Z} (ho : IsOpen U) (hz : 0 ∈ U) :
    ∃ n ∈ R, 0 < n ∧ n • a ∈ U := by
  obtain ⟨V,hV,hzV,hs⟩ := tiny ho hz
  obtain ⟨W,hW,hzW,hk⟩ := tiny hV hzV
  have ha := along_open _ (dense_minimal hd) hW ⟨0,hzW⟩ 0
  obtain ⟨B,hb⟩ := second_difference (positive_syndetic ha)
  obtain ⟨n,hn,hp,hq⟩ := h B.d B.pos B.ε B.rad B.α
  have hh {t : ℤ} (ht : t ∈ Diff {j : ℤ | byStep a j 0 ∈ W}) : t • a ∈ V := by
    obtain ⟨j,hx,hy⟩ := ht
    have hw := hk _ hx _ hy
    change (j+t) • a + 0 - (j • a + 0) ∈ V at hw
    simpa [add_smul] using hw
  obtain ⟨j,h₁,h₂⟩ := hb (show (n:ℤ) ∈ B.region from fun i => by simpa using hq i)
  refine ⟨n,hn,hp,?_⟩
  simpa [add_smul] using hs _ (hh h₁) _ (hh h₂)

theorem compact_hits [CompactSpace Z] {R : Set ℕ} (h : Bohr R)
    (a : Z) {U : Set Z} (ho : IsOpen U) (hz : 0 ∈ U) :
    ∃ n ∈ R, 0 < n ∧ n • a ∈ U := by
  let : CompactSpace (carrier a) := compact a
  obtain ⟨n,hn,hp,hh⟩ := dense_hits h _ (generates a)
    (ho.preimage continuous_subtype_val) (show ((0:carrier a).val) ∈ U from hz)
  exact ⟨n,hn,hp,hh⟩

end Katznelson.Steps
end
