module
public import Szemeredi.ArrayProduce
public import Szemeredi.GraphPosterior

/-! # Posterior coupling equivariant for the distinguished index permutations -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Keys)
open Graph.Lift

variable {d : ℕ} {X M Z : Type} [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace Z]
  {ρ : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)

def nodePerm (σ : Fin d → Equiv.Perm ℕ) : Full d M ≃ᵐ Full d M where
  toFun z := z ∘ rename σ
  invFun z := z ∘ rename (fun i => (σ i).symm)
  left_inv z := by
    funext u
    refine congrArg z (Subtype.ext (funext fun i => ?_))
    cases h : u.val i <;> simp [rename,h]
  right_inv z := by
    funext u
    refine congrArg z (Subtype.ext (funext fun i => ?_))
    cases h : u.val i <;> simp [rename,h]
  measurable_toFun := Measurable.of_eval fun _ => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ => measurable_pi_apply _

abbrev LabelSpace (d : ℕ) (Z : Type) := (Fin d → ℕ) → Z

def labelPerm (σ : Fin d → Equiv.Perm ℕ) : LabelSpace d Z ≃ᵐ LabelSpace d Z where
  toFun z := z ∘ act σ
  invFun z := z ∘ act (fun i => (σ i).symm)
  left_inv z := by funext s; refine congrArg z (funext fun i => ?_); simp [act]
  right_inv z := by funext s; refine congrArg z (funext fun i => ?_); simp [act]
  measurable_toFun := Measurable.of_eval fun _ => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ => measurable_pi_apply _

def labelsOf (ℓ : Cell (Face d) X → Z) (o : M → X) (z : Source d M) : LabelSpace d Z :=
  fun s => ℓ (augment K (each o) z ∘ cell s)

variable {o v : M → X} {ℓ : Cell (Face d) X → Z}

theorem labelsOf_meas (hℓ : Measurable ℓ) (ho : Measurable o) : Measurable (labelsOf K ℓ o) :=
  Measurable.of_eval fun _ => hℓ.comp (Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp (augment_meas K (each_meas ho)))

omit [MeasurableSpace M] in
theorem augment_permute (o : M → X) (σ : Fin d → Equiv.Perm ℕ) (z : Source d M) :
    augment K (each o) (permute σ z) = augment K (each o) z ∘ rename (evenAt σ) :=
  grow_permute K σ (each o z.1,z.2)

omit [MeasurableSpace M] in
theorem labelsOf_permute (ℓ : Cell (Face d) X → Z) (o : M → X) (σ : Fin d → Equiv.Perm ℕ)
    (z : Source d M) :
    labelsOf K ℓ o (permute σ z) = labelPerm (evenAt σ) (labelsOf K ℓ o z) := by
  funext s
  change ℓ (augment K (each o) (permute σ z) ∘ cell s) =
    ℓ (augment K (each o) z ∘ cell (act (evenAt σ) s))
  rw [augment_permute]
  exact congrArg ℓ (funext fun i => congrArg (augment K (each o) z) (rename_cell _ _ _))

def Symmetric (π : Measure (Full d M)) : Prop :=
  ∀ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) →
    MeasurePreserving (fun x => x ∘ rename σ) π π

abbrev Paired (d : ℕ) (M : Type) := Source d M × Noise d

abbrev Coupled (π : Measure (Full d M)) (ℓ : Cell (Face d) X → Z) (o v : M → X)
    (μ : Measure (Paired d M)) :=
  Graph.Posterior.Coupling (dataLaw d π) (dataLaw d π) Prod.fst (labelsOf K ℓ o)
    (labelsOf K ℓ v) μ

def outcome (v : M → X) (z : Paired d M) : Full d X :=
  augment K (each v) (z.1.1,z.2)

variable {π : Measure (Full d M)} {μ : Measure (Paired d M)}

theorem coupled_symmetry [IsProbabilityMeasure π] (hs : Symmetric π) (hc : Coupled K π ℓ o v μ)
    (σ : Fin d → Equiv.Perm ℕ) (hσ : ∀ i, finiteSupport (σ i)) :
    ∃ T : Paired d M → Paired d M, MeasurePreserving T μ μ ∧
      (∀ z, (T z).1 = permute σ z.1) ∧ ∀ z, outcome K v (T z) =
        outcome K v z ∘ rename (evenAt σ) := by
  let u := fun r : Noise d => r ∘ rename (evenAt σ)
  have hu : MeasurePreserving u (noise _) (noise _) := noise_on (rename_inj _)
  have ht : MeasurePreserving (permute σ) (dataLaw d π) (dataLaw d π) := (hs σ hσ).prod hu
  refine ⟨Prod.map (permute σ) u,?_,fun _ => rfl,fun z => augment_permute K v σ (z.1.1,z.2)⟩
  exact hc.invariant ht (nodePerm σ) (labelPerm (evenAt σ)) hu.measurable
    (fun _ => rfl) (labelsOf_permute K ℓ o σ) ht
    (Eventually.of_forall (labelsOf_permute K ℓ v σ))

theorem couple [StandardBorelSpace Z] [IsProbabilityMeasure π]
    (hℓ : Measurable ℓ) (ho : Measurable o) (hv : Measurable v)
    (he : marked π (noise _) (labelsOf K ℓ o) = marked π (noise _) (labelsOf K ℓ v)) :
    ∃ μ : ProbabilityMeasure (Paired d M), Coupled K π ℓ o v (μ : Measure (Paired d M)) :=
  Graph.Posterior.coupling measurable_fst (labelsOf_meas K hℓ ho) (labelsOf_meas K hℓ hv) he

end Szemeredi.Seeds.Grid
