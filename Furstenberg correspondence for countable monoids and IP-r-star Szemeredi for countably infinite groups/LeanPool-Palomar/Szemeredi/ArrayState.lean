module
public import Szemeredi.ArrayFuture
public import Szemeredi.ArraySampler

/-! # Finite sampling states and their information -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {n : ℕ} {Ω X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem observed_pair (a : Ω → X) (b : Ω → Y) :
    observed (fun w => (a w,b w)) = observed a ⊔ observed b :=
  MeasurableSpace.comap_prodMk a b

theorem observed_pi {I : Type*} (z : Ω → I → X) :
    observed z = ⨆ i, observed (fun w => z w i) := by
  change MeasurableSpace.comap z (⨆ i : I, MeasurableSpace.comap (fun w : I → X => w i) inferInstance) = _
  rw [MeasurableSpace.comap_iSup]
  apply iSup_congr
  intro i
  rw [MeasurableSpace.comap_comp]
  rfl

namespace Diagram

abbrev Parents (n : ℕ) := Fin n → Set (Fin n)
abbrev State (n : ℕ) (X Y : Type*) := (Fin n → Y) × (Fin n → X)
abbrev Summary (K : Parents n) (X Y : Type*) (i : Fin n) := (K i → Y) × X

def summary (K : Parents n) (i : Fin n) (z : State n X Y) : Summary K X Y i :=
  (fun j => z.1 j.val, z.2 i)

theorem measurable_summary (K : Parents n) (i : Fin n) :
    Measurable (summary (X := X) (Y := Y) K i) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd)

def write (i : Fin n) (z : State n X Y × Y) : State n X Y :=
  (Function.update z.1.1 i z.2, z.1.2)

theorem measurable_write (i : Fin n) : Measurable (write (X := X) (Y := Y) i) := by
  refine Measurable.prodMk (Measurable.of_eval fun j => ?_)
    (measurable_snd.comp measurable_fst)
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact measurable_snd
  simp only [Function.update_of_ne h]
  exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)

variable (K : Parents n) (a : Ω → Fin n → X) (b : Ω → Fin n → Y) (y₀ : Y)

def stage (j : ℕ) (w : Ω) : State n X Y :=
  (fun i => if i.val < j then b w i else y₀, a w)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem stage_final : stage a b y₀ n = fun w => (b w,a w) := by
  ext w i <;> simp [stage]

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem write_stage (i : Fin n) (w : Ω) :
    write i (stage a b y₀ i.val w, b w i) = stage a b y₀ (i.val+1) w := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : j = i
  · subst j
    simp [write, stage]
  have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
  simp only [write, stage, Function.update_of_ne h, he]

abbrev fields {Z : Type*} [MeasurableSpace Z] (z : Ω → Fin n → Z) (i : Fin n) :=
  observed (fun w => z w i)

abbrev lower {Z : Type*} [MeasurableSpace Z] (z : Ω → Fin n → Z) (i : Fin n) :=
  ⨆ j : K i, fields z j.val

theorem observed_stage (j : ℕ) :
    observed (stage a b y₀ j) = prior (fields b) j ⊔ ⨆ i, fields a i := by
  unfold stage
  rw [observed_pair, observed_pi, observed_pi a]
  congr 1
  apply iSup_congr
  intro i
  by_cases h : i.val < j
  · simp [h,fields]
  simp [h,observed]

theorem observed_summary (ho : ∀ i, ∀ j ∈ K i, j.val < i.val) (i : Fin n) :
    observed (summary K i ∘ stage a b y₀ i.val) = lower K b i ⊔ fields a i := by
  have he : summary K i ∘ stage a b y₀ i.val = fun w => ((fun j : K i => b w j.val),a w i) := by
    funext w
    exact Prod.ext (funext fun j => ite_eq_left (ho _ _ j.prop)) rfl
  rw [he, observed_pair, observed_pi]

theorem lower_prior {Z : Type*} [MeasurableSpace Z] (z : Ω → Fin n → Z)
    (ho : ∀ i, ∀ j ∈ K i, j.val < i.val) (i : Fin n) : lower K z i ≤ prior (fields z) i.val :=
  iSup_le fun j => le_iSup₂_of_le j.val (ho i _ j.prop) le_rfl

variable [MeasurableSpace Ω]

theorem measurable_stage (ha : Measurable a) (hb : Measurable b) (j : ℕ) :
    Measurable (stage a b y₀ j) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) ha
  by_cases h : i.val < j
  · simp only [ite_eq_left h]
    exact hb.eval
  simp only [ite_eq_right h]
  exact measurable_const

end Diagram
end Szemeredi.Seeds
