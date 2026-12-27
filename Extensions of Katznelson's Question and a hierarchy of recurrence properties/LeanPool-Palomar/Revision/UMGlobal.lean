module
public import Revision.UMUnite

/-! Global tangent configurations, reconstructed from all finite observation windows. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace
namespace Model
variable {K E I : Type} [Group K] [TopologicalSpace K] [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] [CompactSpace K] [IsTopologicalGroup K]
    (ρ : Model K E)

variable (B : Subgroup (I → K)) (hc : IsClosed (B : Set (I → K)))

def lie : Submodule ℝ (I → E) where
  carrier := {v | ∀ (F : Set I) [Fintype F], (fun i : F => v i.val) ∈ (ρ.matrix B hc F).tangent}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' hv hw F _ := Submodule.add_mem _ (hv F) (hw F)
  smul_mem' c _ hv F _ := Submodule.smul_mem _ c (hv F)

omit [IsTopologicalGroup K] in
theorem restricted {v : I → E} (hv : v ∈ ρ.lie B hc) (F : Set I) [Fintype F] :
    (fun i : F => v i.val) ∈ (ρ.matrix B hc F).tangent := hv F

omit [IsTopologicalGroup K] in
theorem section_exp {v : I → E} (hv : v ∈ ρ.lie B hc) (t : ℝ) :
    ∃ x ∈ B, ∀ i : I, ρ.rep (x i) = exp (t • v i) := by
  classical
  let U (i : I) := {x : I → K | ρ.rep (x i) = exp (t • v i)}
  have hu (i : I) : IsClosed (U i) :=
    isClosed_eq (ρ.cont.comp (continuous_apply i)) continuous_const

  have hs (s : Finset I) : ((B : Set (I → K)) ∩ ⋂ i ∈ s, U i).Nonempty := by
    obtain ⟨x,hx⟩ := (ρ.restricted B hc hv (↑s : Set I)) t
    refine ⟨x.val,x.property,Set.mem_iInter₂.mpr fun i hi => ?_⟩
    have hi' := congrFun hx (⟨i,hi⟩ : (↑s : Set I))
    rw [per_slot] at hi'
    exact hi'
  obtain ⟨x,hx,h⟩ := hc.isCompact.inter_iInter_nonempty U hu hs
  exact ⟨x,hx,fun i => Set.mem_iInter.mp h i⟩

omit [IsTopologicalGroup K] in
theorem of_sections {v : I → E}
    (h : ∀ t : ℝ, ∃ x ∈ B, ∀ i : I, ρ.rep (x i) = exp (t • v i)) :
    v ∈ ρ.lie B hc := by
  intro F _ t
  obtain ⟨x,hx,he⟩ := h t
  refine ⟨⟨x,hx⟩,funext fun i => ?_⟩
  rw [per_slot]
  exact he _


variable [FiniteDimensional ℝ E] [ProperSpace E] [Countable I] [Nonempty I]
theorem realize {F : Set I} [Fintype F] {v : F → E}
    (hv : v ∈ (ρ.matrix B hc F).tangent) :
    ∃ w ∈ ρ.lie B hc, ∀ i : F, w i.val = v i := by
  classical
  obtain ⟨S,hm,h0,hf,hu⟩ := exhaustive F (Set.toFinite F)
  subst F
  let _ (n : ℕ) : Fintype (S n) := (hf n).fintype
  obtain ⟨w,he,hw⟩ := paste S hm hu
    (fun n => ((ρ.matrix B hc (S n)).tangent : Set (S n → E)))
    (fun n _ h => ρ.extend_window B hc (hm (Nat.le_succ n)) h) v hv
  refine ⟨w,?_,he⟩
  intro G _ t
  obtain ⟨n,hn⟩ := dominated hm hu (Set.toFinite G)
  obtain ⟨x,hx⟩ := hw n t
  refine ⟨x,funext fun i => ?_⟩
  have hg := congrFun hx (⟨i.val,hn i.property⟩ : S n)
  rw [per_slot] at hg ⊢
  exact hg

end Model

end Curves

end Katznelson.Expressions
end
