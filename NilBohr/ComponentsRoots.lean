module

public import NilBohr.ComponentsContract
public import NilBohr.ComponentsCover

/-!
# Local square roots in the covering group

Restrict the contracting branch to a neighborhood over which the
projection is injective. The lifted branch genuinely squares to its
input by restricting once more so the squares stay in this chart.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Filter Set Function Topology PathCover
open scoped Topology Manifold ContDiff

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup H]

/-- Transfer a local contracting square root through a homomorphism
which is a local homeomorphism at each point. -/
theorem lift_roots (p : H →* G) (hp : IsLocalHomeomorph p)
    (hr : ∀ V ∈ 𝓝 (1 : G), ∃ R : LocalRoots G, R.U ⊆ V) :
    Nonempty (LocalRoots H) := by
  let e := hp.localInverseAt 1
  have h1 : (1 : G) ∈ e.source := by
    rw [← map_one p]
    exact hp.apply_self_mem_localInverseAt_source
  have he1 : e 1 = 1 := by
    rw [← map_one p]
    exact hp.localInverseAt_apply_self
  have ht : (1 : H) ∈ e.target := hp.self_mem_localInverseAt_target
  have hleft (x : G) (hx : x ∈ e.source) : p (e x) = x := hp.apply_localInverseAt_of_mem hx
  have hright (x : H) (hx : x ∈ e.target) : e (p x) = x := by
    have he : ⇑e.symm = p := hp.localInverseAt_symm _
    rw [← he]
    exact e.right_inv hx
  have het : Tendsto e (𝓝 1) (𝓝 1) := he1 ▸ e.continuousAt h1
  have hett : Tendsto (fun x => e x * e x) (𝓝 1) (𝓝 1) := by
    simpa only [one_mul] using het.mul het
  let V := e.source ∩ {x : G | e x * e x ∈ e.target}
  obtain ⟨R,hs⟩ := hr V (inter_mem (e.open_source.mem_nhds h1)
    (hett (e.open_target.mem_nhds ht)))
  let U := e.target ∩ p ⁻¹' R.U
  let s : H → H := fun x => e (R.s (p x))
  have hU (x : H) (hx : x ∈ U) : R.s (p x) ∈ V := hs (R.maps hx.2)
  have heq (x : H) (hx : x ∈ U) : p (s x) = R.s (p x) := hleft _ (hU x hx).1
  have hm : MapsTo s U U := by
    intro x hx
    exact ⟨e.map_source (hU x hx).1, show p (s x) ∈ R.U by
      rw [heq x hx]; exact R.maps hx.2⟩
  have heqi (x : H) (hx : x ∈ U) (n : ℕ) : p (s^[n] x) = R.s^[n] (p x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',heq _ (hm.iterate n hx),ih]
  refine ⟨{
    U := U
    s := s
    ho := e.open_target.inter (R.ho.preimage hp.continuous)
    h1 := ⟨ht,show p 1 ∈ R.U by rw [map_one]; exact R.h1⟩
    cont := e.continuousOn.comp
      (R.cont.comp hp.continuous.continuousOn (fun _ hx => hx.2)) (fun x hx => (hU x hx).1)
    maps := hm
    sq := ?_
    inj := ?_
    shrink := ?_
  }⟩
  · intro x hx
    apply hp.injOn_localInverseAt_target (hU x hx).2 hx.1
    rw [map_mul, heq x hx, R.sq _ hx.2]
  · intro x hx y hy he
    apply hp.injOn_localInverseAt_target hx.1 hy.1
    apply R.inj hx.2 hy.2
    exact (map_mul p _ _).symm.trans ((congrArg p he).trans (map_mul p _ _))
  · intro W hw
    filter_upwards [R.shrink (e ⁻¹' W) (het hw)] with n hn
    intro x hx
    have hi : e (R.s^[n] (p x)) ∈ W := hn hx.2
    rwa [← heqi x hx,hright _ (hm.iterate n hx).1] at hi

theorem lie_roots (M : Nilrotation) (V : Set M.G) (hv : V ∈ 𝓝 (1 : M.G)) :
    ∃ R : LocalRoots M.G, R.U ⊆ V := by
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let : ProperSpace M.E := FiniteDimensional.proper ℝ M.E
  exact root_chart (chartAt M.E (1 : M.G)) (mem_chart_source _ _) chart_squaring V hv

theorem roots (M : Nilrotation) [IsTopologicalGroup M.G] :
    Nonempty (LocalRoots (Cover M.G)) :=
  lift_roots _ (π_local (chart_paths M.E)) (lie_roots M)

/-- The covering construction together with the contracting branch of
the local inverse of squaring. -/
theorem cover_roots (M : Nilrotation) [ConnectedSpace M.G] :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : T2Space H) (_ : LocallyCompactSpace H) (_ : Group.IsNilpotent H)
      (_ : PathConnectedSpace H) (_ : LocallyPathConnectedSpace H) (p : H →* M.G),
      LoopsContract H ∧ Continuous p ∧ IsOpenMap p ∧ Surjective p ∧
      DiscreteTopology (M.Γ.comap p) ∧ CompactSpace (H ⧸ M.Γ.comap p) ∧
      (M.Γ.comap p).FG ∧ Nonempty (LocalRoots H) := by
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let : ProperSpace M.E := FiniteDimensional.proper ℝ M.E
  let : LocallyCompactSpace M.G := ChartedSpace.locallyCompactSpace M.E M.G
  let : LocallyPathConnectedSpace M.G := ChartedSpace.locallyPathConnectedSpace M.E M.G
  let : PathConnectedSpace M.G := PathConnectedSpace.of_locallyPathConnectedSpace
  have h : SmallPaths M.G := chart_paths M.E
  let : T2Space (Cover M.G) := hausdorff h
  let : LocallyCompactSpace (Cover M.G) := locally_compact h
  let : LocallyPathConnectedSpace (Cover M.G) := locally_path_connected h
  let : DiscreteTopology (M.Γ.comap (π M.G)) := discrete_comap _ _ (π_local h)
  let : CompactSpace (Cover M.G ⧸ M.Γ.comap (π M.G)) :=
    compact_comap M.Γ _ (π_cont M.G) (π_open h) (π_onto M.G)
  exact ⟨Cover M.G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    nilpotent h,inferInstance,inferInstance,π M.G,contract_cover h,π_cont M.G,π_open h,
    π_onto M.G,inferInstance,inferInstance,lattice_fg _,roots M⟩

end NilBohr.NilSystems.Components
