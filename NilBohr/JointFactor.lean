module

public import NilBohr.FactorArgument
public import NilBohr.ArithmeticFilter

/-! # Separating factors and their joint image

Second countability permits a sequence of factors that separates exactly the
pairs separated by the whole class. Its joint image is compact metrizable.
Arithmetic returns pass to this image without an orbit-closure theorem.
-/

@[expose] public section
noncomputable section

namespace NilBohr
open ProLimits TopologicalSpace Set Function Filter Arithmetic TopologicalReturnTimes
open scoped Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {T : X ≃ₜ X} {R : Y ≃ₜ Y} {Q : Z ≃ₜ Z} {π : X → Y} {f : X → Z}

/-- Descend a factor map constant on the fibers of a compact factor. -/
theorem FactorMap.descend [CompactSpace X] [T2Space Y]
    (h : FactorMap T R π) (h' : FactorMap T Q f)
    (hker : ∀ x y, π x = π y → f x = f y) :
    ∃ g : Y → Z, FactorMap R Q g ∧ f = g ∘ π := by
  let g := f ∘ surjInv h.onto
  have he (x : X) : f x = g (π x) :=
    hker _ _ (rightInverse_surjInv h.onto (π x)).symm
  have e : f = g ∘ π := funext he
  refine ⟨g, ⟨?_, ?_, ?_⟩, e⟩
  · exact (h.cont.isClosedMap.isQuotientMap h.cont h.onto).continuous_iff.mpr (e ▸ h'.cont)
  · intro z
    obtain ⟨x, rfl⟩ := h'.onto z
    exact ⟨_, (he x).symm⟩
  · intro y
    obtain ⟨x, rfl⟩ := h.onto y
    rw [← h.intertwine, ← he, ← he, h'.intertwine]

/-- A single factor in a specified class of systems. -/
structure TestFactor (K : SystemClass) (T : X ≃ₜ X) where
  stage : Stage
  belongs : K stage.X stage.T
  p : X → stage.X
  map : FactorMap T stage.T p

namespace TestFactor
variable {K : SystemClass}

/-- The equivalence relation cut out by all single-stage tests. -/
def Same (K : SystemClass) (T : X ≃ₜ X) (x y : X) : Prop :=
  ∀ A : TestFactor K T, A.p x = A.p y

/-- One countable collection works for all pairs at once. -/
theorem sequence [CompactSpace X] [MetrizableSpace X] (D : TestFactor K T) :
    ∃ A : ℕ → TestFactor K T, ∀ x y, (∀ n, (A n).p x = (A n).p y) → Same K T x y := by
  let O (B : TestFactor K T) : Set (X × X) := {z | B.p z.1 ≠ B.p z.2}
  have ho (B) : IsOpen (O B) :=
    (isClosed_eq (B.map.cont.comp continuous_fst) (B.map.cont.comp continuous_snd)).isOpen_compl
  obtain ⟨s, hs, hu⟩ := isOpen_iUnion_countable O ho
  obtain ⟨A, hA⟩ := (hs.insert D).exists_eq_range (insert_nonempty _ _)
  refine ⟨A, fun x y h B => ?_⟩
  by_contra hn
  have hz : (x,y) ∈ ⋃ i ∈ s, O i := hu.symm ▸ mem_iUnion.mpr ⟨B, hn⟩
  obtain ⟨C, hc, hz'⟩ := mem_iUnion₂.mp hz
  obtain ⟨i, rfl⟩ := (show C ∈ range A by rw [← hA]; exact mem_insert_of_mem _ hc)
  exact hz' (h i)

variable (A : ℕ → TestFactor K T)

def coords (x : X) (i : ℕ) : (A i).stage.X := (A i).p x

theorem coordCont : Continuous (coords A) := continuous_pi fun i => (A i).map.cont

abbrev Image := range (coords A)

instance imageCompact [CompactSpace X] : CompactSpace (Image A) :=
  isCompact_iff_compactSpace.mp (isCompact_range (coordCont A))

def project : X → Image A := rangeFactorization (coords A)

def prodAction : (∀ i, (A i).stage.X) ≃ₜ (∀ i, (A i).stage.X) :=
  Homeomorph.piCongrRight fun i => (A i).stage.T

theorem coordComm : Semiconj (coords A) T (prodAction A) :=
  fun x => funext fun i => (A i).map.intertwine x

def action : Image A ≃ₜ Image A :=
  (prodAction A).subtype (by
    intro z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨T x, coordComm A x⟩
    · rintro ⟨x,hx⟩
      exact ⟨T.symm x, (prodAction A).injective (by
        rw [← coordComm, T.apply_symm_apply, hx])⟩)

theorem projectMap : FactorMap T (action A) (project A) :=
  ⟨(coordCont A).subtype_mk _, rangeFactorization_surjective,
    fun x => Subtype.ext (coordComm A x)⟩

/-- Arithmetic returns pass to the joint image by product convergence. -/
theorem returns (hm : ForwardMinimal T) (h41 : NilSystems.Theorem41 K)
    (z : Image A) : HasSpecialReturnNeighborhoods (action A) z := by
  obtain ⟨x,rfl⟩ := (projectMap A).onto z
  apply hasSpecialReturnNeighborhoods_of_tendsto
  rw [tendsto_subtype_rng]
  apply tendsto_pi_nhds.mpr
  intro i
  have : Nonempty (A i).stage.X := ⟨(A i).p x⟩
  have hr := h41 _ _ (A i).belongs ((A i).map.minimal hm) ((A i).p x)
  rw [tendsto_def]
  intro U hu
  obtain ⟨V,hV,hvo,hx⟩ := mem_nhds_iff.mp hu
  apply mem_of_superset (mem_arithmeticFilter.mpr (hr V hvo hx))
  intro d hd
  rw [mem_preimage, ← (projectMap A).intertwine.iterate_right]
  apply hV
  change (A i).p (T^[d] x) ∈ V
  rw [(A i).map.intertwine.iterate_right]
  exact hd.2

end TestFactor
end NilBohr
