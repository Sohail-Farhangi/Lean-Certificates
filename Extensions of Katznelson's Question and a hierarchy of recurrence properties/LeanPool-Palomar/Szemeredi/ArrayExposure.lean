module
public import Szemeredi.ArrayCopyFields

/-! # Reading a distinguished process from a subgrid of full cell observations -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Grid

open Graph (Cell Face)

variable {d : ℕ} {Ω X Y : Type} {x y : Fin d → ℕ} {j : Face d}

theorem branch_eq {v : Node d} (hv : zeroSupport v ≤ j)
    (h : ∀ i ∈ j.val, x i = y i) : branch x v = branch y v := by
  refine Subtype.ext (funext fun i => ?_)
  cases he : v.val i with
  | none => simp [branch,he]
  | some n =>
    by_cases hn : n = 0
    · have hi : i ∈ j.val := hv ((mem_zeroSupport _ _).mpr (by rwa [hn] at he))
      simp [branch,he,h i hi]
    simp [branch,he,shell,hn]

theorem view_agree (base : X) (h : ∀ i ∈ j.val, x i = y i) (z : Source d X) :
    view base x z j = view base y z j := by
  refine Prod.ext (funext fun i => ?_) (funext fun v => ?_)
  · by_cases hi : i ≤ j
    · have he := cell_eq x y i (fun k hk => h k (hi hk))
      simp [view,pad,hi,he]
    simp [view,pad,hi]
  · by_cases hv : zeroSupport v ≤ j
    · simp [view,pad,hv,branch_eq hv h]
    simp [view,pad,hv]

def Reads (V : (Fin d → ℕ) → Ω → Cell (Face d) X) : Prop :=
  ∀ (j : Face d) (x y : Fin d → ℕ), (∀ i ∈ j.val, x i = y i) → ∀ z, V x z j = V y z j

variable [MeasurableSpace Y] [CountablyGenerated Y]

def facts (F : (Fin d → ℕ) → Ω → Y) (a : Array.Addr d) :=
  F a.1 ⁻¹' natGeneratingSequence Y a.2

theorem facts_meas [MeasurableSpace Ω] {F : (Fin d → ℕ) → Ω → Y} (hF : ∀ x, Measurable (F x)) :
    ∀ a, MeasurableSet (facts F a) := fun _ => hF _ (measurableSet_natGeneratingSequence _)

theorem facts_visible {F : (Fin d → ℕ) → Ω → Y} {B : Set ℕ}
    (hy : ∀ i, y i ∈ B ∨ (i ∈ j.val ∧ y i = x i)) :
    Measurable[Array.faceField (facts F) B x j] (F y) := by
  apply measurable_iff_comap_le.mpr
  conv_lhs => rw [← generateFrom_natGeneratingSequence Y, comap_generateFrom]
  apply generateFrom_le
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  exact Array.bit_meas (facts F) (show (y,n) ∈ Array.block B x j.val from hy)

theorem Reads.visible [MeasurableSpace X] {V : (Fin d → ℕ) → Ω → Cell (Face d) X}
    {F : (Fin d → ℕ) → Ω → Y} {B : Set ℕ}
    (h : Reads V) (hB : B.Nonempty) {f : Y → Cell (Face d) X}
    (hf : Measurable f) (he : ∀ y, V y = f ∘ F y) :
    Measurable[Array.faceField (facts F) B x j] (fun z => V x z j) := by
  obtain ⟨b,hb⟩ := hB
  let t : Fin d → ℕ := fun i => if i ∈ j.val then x i else b
  have ht : ∀ i, t i ∈ B ∨ (i ∈ j.val ∧ t i = x i) := by
    intro i
    by_cases hi : i ∈ j.val <;> simp [t,hi,hb]
  have ha : ∀ i ∈ j.val, x i = t i := fun i hi => (ite_eq_left hi).symm
  have hq : (fun z => V x z j) = fun z => (f (F t z)) j := by
    funext z
    rw [h j x t ha,he]
    rfl
  rw [hq]
  exact (measurable_pi_apply j).comp (hf.comp (facts_visible ht))

end Szemeredi.Seeds.Grid
