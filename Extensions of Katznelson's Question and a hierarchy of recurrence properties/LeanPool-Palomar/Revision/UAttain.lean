module
public import Revision.UMeas
public import Revision.UTransfer

/-! Finite subcover proof of nonemptiness of the areal configuration set; every test retains positive measure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Cocycle
variable {K : Type} [TopologicalSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)

variable [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]

theorem exists_config {G : Type} [Group G] [TopologicalSpace G] {T d : G} {p : Ultra}
    (hp : p ∈ Fiber T Z d) : (α.Attain A p).Nonempty := by
  classical
  by_contra h
  have hh (x : Array A K) :
      ∃ (B : Set Z.Y) (F : Set A.Row) (U : Set (Array A K)), Z.Pos B ∧ F.Finite ∧
       U ∈ 𝓝 (twistBy A 1 (normalize A x)) ∧ ∀ᶠ t in baseF p, ¬α.Result A B F t U := by
    have hn : x ∉ α.Attain A p := fun hm => h ⟨x,hm⟩
    simp only [Attain,Set.mem_ofPred_eq] at hn
    push Not at hn
    obtain ⟨B,hb,F,hf,U,hu,ht⟩ := hn
    exact ⟨B,F,U,hb,hf,by rw [show twistBy A 1 (normalize A x) = normalize A x by ext1; simp [twistBy]]; exact hu,ht⟩
  choose B F U hb hf hu ht using hh
  choose H W V hH hw hw' hv hx h' using fun x => α.transfer A (hu x) (hb x) (hf x)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover V hv
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨D,hd,ha⟩ := α.align B hb W hw (fun x => ⟨1,hw' x⟩) S
  have hL := S.finite_toSet.biUnion (fun x _ => hH x)
  obtain ⟨t,⟨E,he,he'⟩,hbad⟩ :=
    ((row_positive A hp hd hL).and (eventually_all_finset S |>.mpr (fun x _ => ht x))).exists
  obtain ⟨x,hx'⟩ := piece he _ (α.sample_meas A t)
  obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
  obtain ⟨L,hl,hh'⟩ := hx' (V y) ((hv y).mem_nhds hy')
  obtain ⟨j,hj⟩ := ha y hy
  refine hbad y hy (h' y D j hj t ⟨L,hl,fun z hz => ?_⟩)
  obtain ⟨hz₁,hz₂⟩ := hh' hz
  obtain ⟨ha',hb'⟩ := he' _ hz₁
  exact ⟨ha',fun a ha => hb' a (Set.mem_iUnion₂.mpr ⟨y,hy,ha⟩),hz₂⟩

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
