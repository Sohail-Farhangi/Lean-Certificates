module

public import NilBohr.ComponentsLocal

/-!
# The path cover is simply connected

Initial segments give a canonical lift of each based path. A loop in
the cover projects to a contractible loop, since the endpoint of its
canonical lift is the identity. Lift a contraction by the same initial
segment construction. The last endpoints remain fixed by uniqueness.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components.PathCover

open Set Function Topology
open scoped unitInterval

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Initial segment of a path, reparametrized on the unit interval. -/
def segment (f : paths G) (s : I) : paths G :=
  ⟨⟨fun t => f.val (s * t),f.val.continuous.comp (continuous_const.mul continuous_id)⟩,
    by change f.val (s * 0) = 1; rw [mul_zero]; exact f.property⟩

theorem segment_cont (f : paths G) : Continuous (segment f) := by
  have hc : Continuous (fun s => (segment f s).val) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (f.val.continuous.comp continuous_mul)
  exact hc.subtype_mk _

theorem segment_zero (f : paths G) : segment f 0 = 1 := by
  apply Subtype.ext
  ext t
  change f.val (0 * t) = 1
  rw [zero_mul]
  exact f.property

theorem segment_one (f : paths G) : segment f 1 = f := by
  apply Subtype.ext
  ext t
  change f.val (1 * t) = f.val t
  rw [one_mul]

theorem segment_endpoint (f : paths G) (s : I) : endpoint G (segment f s) = f.val s := by
  change f.val (s * 1) = _
  rw [mul_one]

instance paths_connected : PathConnectedSpace (paths G) := by
  have hj (x : paths G) : Joined 1 x :=
    ⟨⟨⟨segment x,segment_cont x⟩,segment_zero x,segment_one x⟩⟩
  exact ⟨inferInstance, fun x y => (hj x).symm.trans (hj y)⟩

instance cover_connected : PathConnectedSpace (Cover G) :=
  QuotientGroup.mk_surjective.pathConnectedSpace QuotientGroup.continuous_mk

variable [T2Space G]

/-- Uniqueness of continuous lifts from a connected interval. -/
theorem unique_lift (h : SmallPaths G) (f g : I → Cover G)
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ s, π G (f s) = π G (g s)) (h0 : f 0 = g 0) : f = g := by
  let : T2Space (Cover G) := hausdorff h
  exact (T2Space.isSeparatedMap (π G)).eq_of_comp_eq (π_local h).isLocallyInjective
    hf hg (funext he) 0 h0

theorem contract_cover (h : SmallPaths G) : LoopsContract (Cover G) := by
  intro f h0 h1
  let a : paths G :=
    ⟨⟨fun t => π G (f t),(π_cont G).comp f.continuous⟩,
      by change π G (f 0) = 1; rw [h0,map_one]⟩
  have hlift : (fun s => (segment a s : Cover G)) = (fun s => f s) := by
    refine unique_lift h _ _ (QuotientGroup.continuous_mk.comp (segment_cont a)) f.continuous
      (fun s => segment_endpoint a s) ?_
    rw [segment_zero,h0,QuotientGroup.mk_one]
  have hn : a ∈ nullLoops G := by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [← segment_one a]
    exact (congrFun hlift 1).trans h1
  obtain ⟨F,hf,hf',hf₀,hf₁⟩ := hn
  let b (s : I) : paths G :=
    ⟨⟨fun t => F (s,t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩,hf₀ s⟩
  have hb0 : b 0 = a := Subtype.ext (ContinuousMap.ext hf)
  have hb1 : b 1 = 1 := Subtype.ext (ContinuousMap.ext hf')
  let L := fun z : I × I => segment (b z.1) z.2
  have hc : Continuous (fun z => (L z).val) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).mul continuous_snd))
  let B : C(I × I,Cover G) := ⟨fun z => (L z : Cover G),
    QuotientGroup.continuous_mk.comp (hc.subtype_mk _)⟩
  have he (s t : I) : B (s,t) = (segment (b s) t : Cover G) := rfl
  have he0 (t : I) : B (0,t) = f t := by rw [he,hb0]; exact congrFun hlift t
  refine ⟨B,he0,?_,?_,?_⟩
  · intro t
    rw [he,hb1]
    rfl
  · intro t
    rw [he,segment_zero,QuotientGroup.mk_one]
  · have hh : (fun s => B (s,1)) = (fun _ => 1) := by
      refine unique_lift h _ _ (B.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const (fun s => ?_) ((he0 _).trans h1)
      rw [he,π_mk,segment_endpoint,map_one (π G)]
      exact hf₁ s
    exact congrFun hh

end NilBohr.NilSystems.Components.PathCover
