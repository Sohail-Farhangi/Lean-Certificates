module
public import Szemeredi.ArrayRealization
public import Szemeredi.ArrayNode
public import Mathlib.Probability.Independence.InfinitePi

/-! # Countable independent uniforms, projections and permutations -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory

namespace Szemeredi.Seeds.Grid

open Graph.Hierarchy

abbrev noise (J : Type) : Measure (Aux J) :=
  Measure.infinitePi fun _ => volume

variable {J I : Type}

theorem independent_noise (J : Type) : iIndepFun (fun j (u : Aux J) => u j) (noise J) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => measurable_pi_apply j)).mpr
  rw [Measure.map_id']
  exact congrArg Measure.infinitePi (funext fun i =>
    ((measurePreserving_eval_infinitePi (fun _ : J => (volume : Measure unitInterval)) i).map_eq).symm)

theorem independent_fields (J : Type) :
    iIndep (Independent.factor (fun _ : J => unitInterval)) (noise J) :=
  (independent_noise J).iIndep

theorem noise_on {e : I → J} (he : Function.Injective e) :
    MeasurePreserving (fun u : Aux J => u ∘ e) (noise J) (noise I) := by
  refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _,?_⟩
  have h := (independent_noise J).precomp he
  exact (h.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply (e i))).trans
    (congrArg Measure.infinitePi (funext fun i =>
      (measurePreserving_eval_infinitePi (fun _ : J => (volume : Measure unitInterval)) (e i)).map_eq))

theorem noise_finite [Fintype I] {e : I → J} (he : Function.Injective e) :
    MeasurePreserving (fun u : Aux J => u ∘ e) (noise J) (uniform I) := by
  refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _,?_⟩
  have h := (independent_noise J).precomp he
  exact (h.map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable)).trans
    (congrArg Measure.pi (funext fun i =>
      (measurePreserving_eval_infinitePi (fun _ : J => (volume : Measure unitInterval)) (e i)).map_eq))

variable {d : ℕ}

theorem cell_inj (s : Fin d → ℕ) : Function.Injective (cell s) :=
  fun _ _ h => by simpa using congrArg support h

theorem rename_cell (σ : Fin d → Equiv.Perm ℕ) (s : Fin d → ℕ) (i : Graph.Face d) :
    rename σ (cell s i) = cell (fun j => σ j (s j)) i := by
  refine Subtype.ext (funext fun j => ?_)
  by_cases h : j ∈ i.val <;> simp [rename,h]

theorem rename_inj (σ : Fin d → Equiv.Perm ℕ) : Function.Injective (rename σ) := by
  intro u v h
  refine Subtype.ext (funext fun i => ?_)
  have he : (u.val i).map (σ i) = (v.val i).map (σ i) := congrFun (congrArg Subtype.val h) i
  cases hu : u.val i <;> cases hv : v.val i <;> simp [hu,hv] at he ⊢
  exact he

theorem origin_iff (s : Fin d → ℕ) (i : Graph.Face d) :
    origin (cell s i) ↔ ∀ j ∈ i.val, s j = 0 := by
  constructor
  · intro h j hj
    exact h j (s j) (by simp [hj])
  intro h j n hn
  by_cases hj : j ∈ i.val
  · simp [hj,h j hj] at hn
    exact hn.symm
  simp [hj] at hn

theorem origin_zero (i : Graph.Face d) : origin (cell 0 i) :=
  (origin_iff _ _).mpr fun _ _ => rfl

theorem origin_eq (u : Node d) (h : origin u) : cell 0 (support u) = u := by
  have ho : origin (cell (address u) (support u)) := by rwa [cell_address]
  exact (cell_eq _ _ _ (fun i hi => ((origin_iff _ _).mp ho i hi).symm)).trans (cell_address u)

end Szemeredi.Seeds.Grid
