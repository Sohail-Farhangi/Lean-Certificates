module

public import NilBohr.HKMHomogeneous
public import NilBohr.ComponentsLocalRoots
public import NilBohr.ComponentsRecognize
public import NilBohr.NilSystems

/-!
# Recognition of a Lie tower as a nilsystem

The topological group of translations has a Euclidean chart and
contracting local square roots by induction through its local central
extensions. Its lattice then gives the required compatible Lie structure.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function Face Topology Filter TopologicalSpace Motions NilSystems
open NilSystems.Components
open scoped ContDiff Manifold

private noncomputable def trivialRoots : LocalRoots PUnit.{1} where
  U := univ
  s := id
  ho := isOpen_univ
  h1 := trivial
  cont := continuousOn_id
  maps := mapsTo_id _
  sq := fun _ _ => rfl
  inj := fun _ _ _ _ _ => Subsingleton.elim _ _
  shrink := fun _ hV => Eventually.of_forall fun n x _ =>
    (Subsingleton.elim (1 : PUnit.{1}) (id^[n] x)) ▸ mem_of_mem_nhds hV

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    {d : ℕ} {T : X ≃ₜ X} {H : FiniteOrder T d}

theorem Motions.base_extension {ι : Type} [Fintype ι] (L : LocalChart (FiberGroup H) ι)
    (hd : d = 1) : LocalExtension L (1 : Motions H →* PUnit.{1}) (central H) := by
  refine ⟨continuous_const,fun _ _ => isOpen_discrete _,central_cont H,central_inj H,
    fun _ => rfl,central_comm,Eventually.of_forall (fun g _ => base_central H hd g),?_⟩
  exact ⟨fun _ => 1,rfl,univ,univ_mem,continuousOn_const,fun _ _ => rfl⟩

theorem LieTower.local_data (h : LieTower H) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : ChartedSpace E (Motions H)), Nonempty (LocalRoots (Motions H)) := by
  induction h with
  | base h hd =>
    obtain ⟨ι,_,⟨L⟩⟩ := h
    have e := base_extension L hd
    let B := Fin 0 → ℝ
    let : ChartedSpace B PUnit.{1} := (Homeomorph.homeomorphOfUnique B PUnit.{1}).chartedSpace
    obtain ⟨c⟩ := e.chart B
    exact ⟨B × (ι → ℝ),inferInstance,inferInstance,inferInstance,c,e.local_roots trivialRoots⟩
  | @step X Y _ _ _ _ _ _ _ _ T R π d m H J P h _ _ ih =>
    obtain ⟨ι,_,⟨L⟩⟩ := h
    obtain ⟨E,_,_,_,_,⟨r⟩⟩ := ih
    let : ProperSpace E := FiniteDimensional.proper ℝ E
    let : LocallyCompactSpace (Motions J) := ChartedSpace.locallyCompactSpace E _
    have e := P.extension J L
    obtain ⟨c⟩ := e.chart E
    exact ⟨E × (ι → ℝ),inferInstance,inferInstance,inferInstance,c,e.local_roots r⟩

theorem LieTower.isNil (h : LieTower H) : IsNil X T := by
  let x := Classical.arbitrary X
  let Γ := LocalMotion.stabilizer H x
  have hM := h.local_motion
  let : DiscreteTopology Γ := hM.discrete_stabilizer x
  let e := (hM.homeomorphic x).homeomorph (LocalMotion.evaluate H x)
  let : CompactSpace (Motions H ⧸ Γ) := e.symm.compactSpace
  obtain ⟨E,_,_,_,_,⟨R⟩⟩ := h.local_data
  obtain ⟨F,_,_,_,_,_⟩ := NilSystems.Components.recognize E Γ R
  let N : Nilrotation := {
    G := Motions H
    E := F
    Γ := Γ
    g := time H
  }
  refine ⟨N,e.symm,?_⟩
  intro y
  obtain ⟨q,rfl⟩ := e.surjective y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  rw [e.symm_apply_apply]
  apply e.injective
  rw [e.apply_symm_apply]
  rfl

end NilBohr.HKM
