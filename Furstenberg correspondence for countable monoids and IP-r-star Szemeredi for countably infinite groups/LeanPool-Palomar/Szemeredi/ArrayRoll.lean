module
public import Szemeredi.ArrayNoise
public import Szemeredi.ArrayReplay

/-! # Countable replicated draws from one finite hierarchy -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform)

variable {d : ℕ} {X : Type} [MeasurableSpace X]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)

abbrev Noise (d : ℕ) := Aux (Node d)
abbrev Full (d : ℕ) (X : Type) := Cell (Node d) X

def roll (u : Noise d) (j : Node d) : X :=
  K.replay (u ∘ cell (address j)) (support j)

theorem roll_cell (u : Noise d) (s : Fin d → ℕ) :
    roll K u ∘ cell s = K.replay (u ∘ cell s) := by
  funext i
  simp only [Function.comp_apply,roll,support_cell]
  apply K.replay_agree
  intro j hj
  have h : cell s j ≤ cell (address (cell s i)) (support (cell s i)) := by
    rw [cell_address]
    exact cell_mono s hj
  have he := cell_of_le h
  rw [support_cell] at he
  exact congrArg u he

theorem roll_meas : Measurable (roll K) :=
  Measurable.of_eval fun j => (measurable_pi_apply (support j)).comp
    (K.replay_meas.comp (Measurable.of_eval fun _ => measurable_pi_apply _))

theorem roll_local (j : Node d) :
    Measurable[field unitInterval (Iic j)] (fun u => roll K u j) := by
  refine (K.replay_local (support j)).comp ?_
  apply measurable_iff_comap_le.mpr
  simp only [field,localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate,MeasurableSpace.comap_comp]
  have h : cell (address j) i ≤ j :=
    (cell_mono _ (show i ≤ support j from hi)).trans_eq (cell_address j)
  exact le_localField (coordinate unitInterval) (show cell (address j) i ∈ Iic j from h)

theorem roll_equivariant (σ : Fin d → Equiv.Perm ℕ) (u : Noise d) :
    roll K (u ∘ rename σ) = roll K u ∘ rename σ := by
  funext j
  obtain ⟨s,i,hj⟩ : ∃ s i, j = cell s i := ⟨_,_,(cell_address j).symm⟩
  rw [hj]
  let t := fun r => σ r (s r)
  change (roll K (u ∘ rename σ) ∘ cell s) i = roll K u (rename σ (cell s i))
  rw [roll_cell,rename_cell]
  have he : (u ∘ rename σ) ∘ cell s = u ∘ cell t := funext fun k =>
    congrArg u (rename_cell σ s k)
  rw [he,← roll_cell]
  rfl

end Szemeredi.Seeds.Grid
