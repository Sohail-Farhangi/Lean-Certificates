module
public import Szemeredi.GraphUnique
public import Szemeredi.MomentsGridLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Replicated grids are determined by their origin and fresh extensions -/
open Seeds.Grid MeasurableSpace
namespace Replicas

variable {d : ℕ} {X : Type} [m : MeasurableSpace X]
    {α β : Measure (Cell (Node d) X)} {ρ ν : ProbabilityMeasure (Cell (Face d) X)}

abbrev view (s : Fin d → ℕ) (w : Cell (Node d) X) := w ∘ cell s

theorem view_meas (s : Fin d → ℕ) : Measurable (view (X := X) s) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

def FreshPart (α : Measure (Cell (Node d) X)) (j : Node d) : Prop :=
  Seeds.RelativeTo α (coordinate X j) (field X (away j)) (field X (Iio j))

structure Grid (ρ ν : ProbabilityMeasure (Cell (Face d) X)) (α : Measure (Cell (Node d) X)) : Prop where
  base : MeasurePreserving (view 0) α (ν : Measure _)
  off : ∀ s : Fin d → ℕ, s ≠ 0 → MeasurePreserving (view s) α (ρ : Measure _)
  fresh : ∀ i, ¬ origin i → FreshPart α i

variable {α₀ α₁ : ProbabilityMeasure (Cell (Node d) X)}

theorem reference (h : Moments.Grid.GridLaw ρ ν α₀ α₁) : Grid ρ ρ (α₀ : Measure _) :=
  ⟨h.reference 0,fun s _ => h.reference s,fun i _ => h.reference_fresh i⟩

theorem witness (h : Moments.Grid.GridLaw ρ ν α₀ α₁) : Grid ρ ν (α₁ : Measure _) :=
  ⟨h.witness,h.off,h.witness_fresh⟩

theorem view_agree {s : Fin d → ℕ}
    (ha : MeasurePreserving (view s) α (ρ : Measure _))
    (hb : MeasurePreserving (view s) β (ρ : Measure _))
    {S : Set (Node d)} (hs : ∀ i ∈ S, cell s (support i) = i) :
    Agree α β (field X S) := by
  have hm : field X S ≤ (inferInstance : MeasurableSpace (Cell (Face d) X)).comap (view s) := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    have he : (fun z : Cell (Node d) X => z i) =
        (fun v => v (support i)) ∘ view s := by
      funext z
      exact congrArg z (hs i hi).symm
    unfold coordinate
    rw [he,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  intro A hA
  obtain ⟨B,hB,rfl⟩ := measurableSet_comap.mp (hm A hA)
  rw [ha.measure_preimage hB.nullMeasurableSet,hb.measure_preimage hB.nullMeasurableSet]

omit m in
theorem origin_down : Agree.Down {i : Node d | origin i} := by
  intro i j hij hj r y hy
  exact hj r y (hij r y hy)

omit m in
theorem address_ne {i : Node d} (hi : ¬ origin i) : address i ≠ 0 := by
  intro he
  apply hi
  intro r n hn
  simpa [address,hn] using congrFun he r

omit m in
theorem origin_cell {i : Node d} (hi : origin i) : cell 0 (support i) = i := by
  refine (cell_eq _ (address i) _ ?_).trans (cell_address _)
  intro r hr
  obtain ⟨n,hn⟩ := Option.ne_none_iff_exists'.mp ((mem_support _ _).mp hr)
  simp [address,hn,hi r n hn]

variable [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {τ : ProbabilityMeasure (Cell (Face d) X)}

theorem agreement (h : Grid ρ ν α) (h' : Grid ρ τ β)
    {S : Set (Node d)} (hs : Agree.Down S)
    (ha : Agree α β (field X (S ∩ {i | origin i}))) :
    Agree α β (field X S) := by
  have hc : Agree.Compatible α β (coordinate X) (S ∩ {i | origin i}) S := by
    refine ⟨coord_le,ha,fun _ _ hij hj => ⟨hs hij hj.1,origin_down hij hj.2⟩,
      fun i hi he => h.fresh i (fun e => he ⟨hi,e⟩),
      fun i hi he => h'.fresh i (fun e => he ⟨hi,e⟩),?_⟩
    intro i hi he
    have hn := address_ne (show ¬ origin i from fun e => he ⟨hi,e⟩)
    have hv := view_agree (h.off _ hn) (h'.off _ hn) (S := Iic i)
      (fun j hj => cell_of_le (i := support i) (by rw [cell_address]; exact hj))
    exact hv.mono (sup_le (Seeds.le_localField _ (show i ∈ Iic i from self_mem_Iic))
      (Agree.region_mono Iio_subset_Iic_self))
  exact hc.agree (fun _ => Set.toFinite _) hs

theorem unique (h : Grid ρ ν α) (h' : Grid ρ ν β) : α = β := by
  have hh := agreement h h' (S := univ) (fun _ _ _ _ => trivial)
    (view_agree h.base h'.base (fun _ hi => origin_cell hi.2))
  have he : (inferInstance : MeasurableSpace (Cell (Node d) X)) ≤ field X (univ : Set (Node d)) :=
    iSup_le fun i => Seeds.le_localField (coordinate X) (mem_univ i)
  exact Measure.ext fun A hA => hh A (he A hA)

def avoiding (r : Fin d) : Set (Node d) := {i | i.val r ≠ some 0}

theorem restricted (h : Grid ρ ν α) (h' : Grid ρ τ β) (r : Fin d) :
    Agree α β (field X (avoiding r)) := by
  have hd : Agree.Down (avoiding r) := fun _ _ hij hj he => hj (hij r 0 he)
  apply agreement h h' hd
  let s : Fin d → ℕ := fun t => if t = r then 1 else 0
  have hn : s ≠ 0 := fun e => by simpa [s] using congrFun e r
  apply view_agree (h.off s hn) (h'.off s hn)
  rintro i ⟨hi,ho⟩
  refine (cell_eq _ 0 _ ?_).trans (origin_cell ho)
  intro t ht
  have ht' : t ≠ r := by
    rintro rfl
    obtain ⟨n,he⟩ := Option.ne_none_iff_exists'.mp ((mem_support _ _).mp ht)
    exact hi (he.trans (congrArg some (ho _ _ he)))
  simp [s,ht']

end Replicas
end Szemeredi.Graph
