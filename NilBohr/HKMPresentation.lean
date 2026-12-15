module

public import NilBohr.HKMRecognition
public import NilBohr.JointFactor
public import Mathlib.Topology.Metrizable.Uniformity

/-!
# Assembling a sequence of Lie tower factors

At stage n refine the preceding factor so that every fiber has diameter
at most 1/(n+1). The resulting maps separate points, and nested compact
fibers realize every compatible sequence. The one-point system can be
used to start the construction at any positive order.
-/

@[expose] public section
noncomputable section
namespace NilBohr.HKM

open Function Set TopologicalSpace Face ProLimits NilSystems

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    {T : X ≃ₜ X} {d : ℕ}

private structure Level (T : X ≃ₜ X) (d : ℕ) where
  stage : Stage
  [nonempty : Nonempty stage.X]
  p : X → stage.X
  J : FiniteOrder stage.T d
  map : FactorMap T stage.T p
  tower : LieTower J

private abbrev singleMap : PUnit.{1} ≃ₜ PUnit.{1} := Homeomorph.refl _

private theorem singleOrder (d : ℕ) (hd : 0 < d) : FiniteOrder singleMap d where
  minimal := by
    rintro x U _ ⟨y,hy⟩
    exact ⟨1,one_pos,(Subsingleton.elim y (singleMap^[1] x)) ▸ hy⟩
  order := fun _ _ _ => Subsingleton.elim _ _
  pos := hd

private theorem singleTower (d : ℕ) (hd : 0 < d) : LieTower (singleOrder d hd) := by
  have hsf (d : ℕ) (hd : 0 < d) : LieFiber (singleOrder d hd) := by
    let A := FiberGroup (singleOrder d hd)
    let : Subsingleton A := ⟨fun x y => Additive.toMul.injective
      (Vertical.ext (fun z => Subsingleton.elim _ _))⟩
    let : Unique A := uniqueOfSubsingleton 0
    let e := Homeomorph.homeomorphOfUnique (Fin 0 → ℝ) A
    refine ⟨Fin 0,inferInstance,⟨0,continuous_const,e.toOpenPartialHomeomorph,
      mem_univ _,funext fun _ => Subsingleton.elim _ _⟩⟩
  induction d with
  | zero => omega
  | succ d ih =>
    have hs := hsf (d+1) hd
    by_cases hz : d = 0
    · exact LieTower.base hs (by omega)
    have h : 0 < d := by omega
    have ht := ih h
    have hf : TopFactor (singleOrder (d+1) hd) singleMap id := by
      refine ⟨⟨continuous_id,surjective_id,fun _ => rfl⟩,?_⟩
      intro x y
      refine ⟨fun _ => ?_,fun _ => Subsingleton.elim _ _⟩
      have he : cut (d+1) x y = fun _ => x := funext fun _ => Subsingleton.elim _ _
      rw [Face.Rel,he]
      exact constant_Q _ _
    exact LieTower.step hf hs rfl ht

omit [Nonempty X] in
theorem presentation (_H : FiniteOrder T d)
    (init : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (_ : Nonempty Y) (R : Y ≃ₜ Y) (π : X → Y) (J : FiniteOrder R d),
      FactorMap T R π ∧ LieTower J)
    (step : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y]
      (R : Y ≃ₜ Y) (π : X → Y) (J : FiniteOrder R d), FactorMap T R π → LieTower J →
      ∀ U : Set (X × X), IsOpen U → (∀ x, (x,x) ∈ U) →
      ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : MetrizableSpace Z)
        (_ : Nonempty Z) (S : Z ≃ₜ Z) (p : X → Z) (K : FiniteOrder S d),
        FactorMap T S p ∧ LieTower K ∧ ∀ x y, p x = p y → π x = π y ∧ (x,y) ∈ U) :
    IsPro IsNil X T := by
  let : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨Y,_,_,_,_,R,π,J,hπ,hJ⟩ := init
  let D : Level T d := ⟨⟨Y,R⟩,π,J,hπ,hJ⟩
  have refineLevel (n : ℕ) (A : Level T d) :
      ∃ B : Level T d, ∀ x y, B.p x = B.p y →
        A.p x = A.p y ∧ dist x y < 1 / ((n : ℝ)+1) := by
    let U := {z : X × X | dist z.1 z.2 < 1 / ((n : ℝ)+1)}
    have ho : IsOpen U := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
    have hu (x : X) : (x,x) ∈ U := by
      change dist x x < _
      rw [dist_self]
      positivity
    let : Nonempty A.stage.X := A.nonempty
    obtain ⟨Z,_,_,_,_,S,p,K,hp,hK,hh⟩ := step _ _ A.p A.J A.map A.tower U ho hu
    exact ⟨⟨⟨Z,S⟩,p,K,hp,hK⟩,hh⟩
  choose next hn using refineLevel
  let A : ℕ → Level T d := Nat.rec D next
  have hr (i : ℕ) := hn i (A i)
  choose b hb using fun i => (A (i+1)).map.descend (A i).map (fun x y h => (hr i x y h).1)
  have hc (i : ℕ) (x : X) : b i ((A (i+1)).p x) = (A i).p x := (congrFun (hb i).2 x).symm
  refine ⟨{
    stage := fun i => (A i).stage
    belongs := fun i => by
      let : Nonempty (A i).stage.X := (A i).nonempty
      exact (A i).tower.isNil
    bond := b
    bondCont := fun i => (hb i).1.cont
    bondOnto := fun i => (hb i).1.onto
    bondComm := fun i => (hb i).1.intertwine
    p := fun i => (A i).p
    cont := fun i => (A i).map.cont
    comm := fun i => (A i).map.intertwine
    compat := hc
    separate := ?_
    realize := ?_
  }⟩
  · intro x y hxy
    by_contra hne
    obtain ⟨n,hlt⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    exact (lt_asymm hlt (hr n x y (hxy (n+1))).2)
  · intro z hz
    let F (i : ℕ) := {x : X | (A i).p x = z i}
    have cl (i) : IsClosed (F i) := isClosed_eq (A i).map.cont continuous_const
    have down (i) : F (i+1) ⊆ F i := by
      intro x hx
      exact (hc i x).symm.trans ((congrArg (b i) hx).trans (hz i))
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F down (fun i => (A i).map.onto (z i)) (cl 0).isCompact cl
    exact ⟨x,mem_iInter.mp hx⟩

theorem presentation_of_step (H : FiniteOrder T d)
    (step : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y]
      (R : Y ≃ₜ Y) (π : X → Y) (J : FiniteOrder R d), FactorMap T R π → LieTower J →
      ∀ U : Set (X × X), IsOpen U → (∀ x, (x,x) ∈ U) →
      ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : MetrizableSpace Z)
        (_ : Nonempty Z) (S : Z ≃ₜ Z) (p : X → Z) (K : FiniteOrder S d),
        FactorMap T S p ∧ LieTower K ∧ ∀ x y, p x = p y → π x = π y ∧ (x,y) ∈ U) :
    IsPro IsNil X T := by
  apply presentation H _ step
  exact ⟨PUnit.{1},inferInstance,inferInstance,inferInstance,inferInstance,singleMap,
    fun _ => PUnit.unit,singleOrder d H.pos,⟨continuous_const,fun _ =>
      ⟨Classical.arbitrary X,Subsingleton.elim _ _⟩,fun _ => rfl⟩,singleTower d H.pos⟩

end NilBohr.HKM
