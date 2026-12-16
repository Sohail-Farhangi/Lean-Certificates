module
public import Katznelson.PointBridge
public import Katznelson.NilProgressions

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

open NilBohr NilSystems

theorem arithmetic_of_each {D : Set ℕ} (h : ∀ s, PointTest s D) : NilBohrRecurrent D := by
  apply (NilBohr.Paper.nilsystem_equivalence D).1.mpr
  rintro X _ _ _ _ T ⟨M,e,he⟩ _ x V hv hx
  obtain ⟨s,hs⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent M.G)
  obtain ⟨n,hn,hp,hh⟩ := h s M hs (e x) (e.symm ⁻¹' V) (hv.preimage e.symm.continuous)
    (by simpa only [Set.mem_preimage,e.symm_apply_apply] using hx)
  have hit (n : ℕ) : e (T^[n] x) = M.g ^ n • e x := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',he,ih,pow_succ',mul_smul]
  refine ⟨n,hn,hp,?_⟩
  rwa [← hit, Set.mem_preimage,e.symm_apply_apply] at hh

theorem nil_iff_each (D : Set ℕ) : NilReturns D ↔ ∀ s, PointTest s D :=
  ⟨nil_point, fun h => nil_geometric (arithmetic_of_each h)⟩

theorem nil_iff_arithmetic (D : Set ℕ) : NilReturns D ↔ NilBohrRecurrent D :=
  ⟨fun h => arithmetic_of_each (nil_point h),nil_geometric⟩

end Katznelson.Steps
end
