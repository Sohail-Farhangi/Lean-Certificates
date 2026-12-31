module

public import PMix.MobilePair
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Measurable graphs cannot carry mass on infinite stabilizer orbits -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory Function
open scoped Classical ENNReal
variable {X Γ : Type*} [MeasurableSpace X] [MeasurableEq X] {g : Γ → X → X}
    {ν : Measure (X × X)} {f : X → X} {N : ℕ}

def choiceSet (g : Γ → X → X) (f : X → X) (i : Fin N → Γ) :=
  {x | (∀ j, g (i j) x = x) ∧ Injective (fun j ↦ g (i j) (f x))}

def above (S : Set X) (f : X → X) := {p : X × X | p.1 ∈ S ∧ p.2 = f p.1}

theorem above_meas {S : Set X} (hs : MeasurableSet S) (hf : Measurable f) :
    MeasurableSet (above S f) :=
  (hs.preimage measurable_fst).inter (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))

theorem choice_meas (hg : ∀ i, Measurable (g i)) (hf : Measurable f) (i : Fin N → Γ) :
    MeasurableSet (choiceSet g f i) := by
  have eq : choiceSet g f i = (⋂ j, {x | g (i j) x = x}) ∩
      (⋂ j, ⋂ k, ⋂ (_ : j ≠ k), {x | g (i j) (f x) = g (i k) (f x)}ᶜ) := by
    ext x
    simp only [choiceSet,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff,Injective]
    exact and_congr_right fun _ ↦ ⟨fun h _ _ hn he ↦ hn (h he),
      fun h _ _ he ↦ Classical.byContradiction (fun hn ↦ h _ _ hn he)⟩

  rw [eq]
  refine (MeasurableSet.iInter fun _ ↦ measurableSet_eq_fun (hg _) measurable_id).inter ?_
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ (measurableSet_eq_fun ((hg _).comp hf) ((hg _).comp hf)).compl

theorem above_le (hg : ∀ i, Measurable (g i)) (hf : Measurable f)
    (hp : ∀ i, MeasurePreserving (Prod.map (g i) (g i)) ν ν)
    {i : Fin N → Γ} {S : Set X} (hs : MeasurableSet S) (hi : S ⊆ choiceSet g f i) (j : Fin N) :
    ν (above S f) ≤ ν (above S (g (i j) ∘ f)) := by
  rw [← (hp (i j)).measure_preimage (above_meas hs ((hg _).comp hf)).nullMeasurableSet]
  apply measure_mono
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x ∈ S at hx
  change y = f x at hy
  change g (i j) x ∈ S ∧ g (i j) y = g (i j) (f (g (i j) x))
  rw [(hi hx).1 j,hy]
  exact ⟨hx,rfl⟩

end PMix.Sectors
