module
public import Revision.GPlace
public import Revision.GPhaseAdd
public import Revision.GInverse
public import Revision.GFetch
public import Mathlib.Combinatorics.Hindman

/-! Measure tests and Definition 16.1. Positivity of the entire intersection, including time zero, is required. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


structure Process where
  Y : Type
  meas : MeasurableSpace Y
  μ : Measure Y
  prob : IsProbabilityMeasure μ
  R : ℤ → Y → Y
  zero : ∀ y, R 0 y = y
  add : ∀ (a b : ℤ) y, R (a+b) y = R a (R b y)
  mp : ∀ a, MeasurePreserving (R a) μ μ

attribute [instance] Process.meas Process.prob

namespace Process
variable (Z : Process)

def Pos (A : Set Z.Y) := MeasurableSet A ∧ 0 < Z.μ A
def Ergodic := ∀ A B, Z.Pos A → Z.Pos B → ∃ k : ℤ, Z.Pos (A ∩ Z.R k ⁻¹' B)

def Part (A : Set Z.Y) (F : Set Time) (t : ℤ) :=
  A ∩ ⋂ f ∈ F, Z.R (f t) ⁻¹' A

theorem mem {A : Set Z.Y} {F : Set Time} {t : ℤ} {y : Z.Y} :
    y ∈ Z.Part A F t ↔ y ∈ A ∧ ∀ f ∈ F, Z.R (f t) y ∈ A := by
  simp [Part]

theorem measure_part {A : Set Z.Y} (hA : Z.Pos A) {F : Set Time} (hF : F.Finite) (t : ℤ) :
    MeasurableSet (Z.Part A F t) :=
  hA.1.inter (MeasurableSet.biInter hF.countable (fun f _ => (Z.mp (f t)).measurable hA.1))

theorem pos_mono {A B : Set Z.Y} (ha : Z.Pos A) (hb : MeasurableSet B) (hs : A ⊆ B) :
    Z.Pos B := ⟨hb,ha.2.trans_le (measure_mono hs)⟩

theorem pos_shift {A : Set Z.Y} (ha : Z.Pos A) (j : ℤ) : Z.Pos (Z.R j ⁻¹' A) :=
  ⟨(Z.mp j).measurable ha.1,by rw [(Z.mp j).measure_preimage ha.1.nullMeasurableSet]; exact ha.2⟩

theorem pos_move {A B : Set Z.Y} (ha : Z.Pos A) (hb : MeasurableSet B) (j : ℤ)
    (he : ∀ y ∈ A, Z.R j y ∈ B) : Z.Pos B := by
  apply Z.pos_mono (Z.pos_shift ha (-j)) hb
  intro y hy
  simpa only [← Z.add,add_neg_cancel,Z.zero] using he _ hy

theorem transport {A B : Set Z.Y} (hb : Z.Pos B) (j : ℤ) (h : A ⊆ Z.R j ⁻¹' B)
    {F : Set Time} (hF : F.Finite) {t : ℤ} (ht : Z.Pos (Z.Part A F t)) :
    Z.Pos (Z.Part B F t) := by
  refine Z.pos_move ht (Z.measure_part hb hF t) j (fun y hy => ?_)
  obtain ⟨ha,he⟩ := Z.mem.mp hy
  refine Z.mem.mpr ⟨h ha,fun f hf => ?_⟩
  rw [← Z.add,add_comm,Z.add]
  exact h (he f hf)

end Process

variable {G : Type} [Group G] [TopologicalSpace G]

def Good (T : G) (Z : Process) (d : G) :=
  ∀ U ∈ 𝓝 d, ∀ W ∈ around, ∀ L : ℤ, ∀ A, Z.Pos A →
    ∀ F : Set Time, F.Finite → (∀ f ∈ F, IntegralCentered f) →
    ∃ t : ℤ, L < t ∧ t ∈ W ∧ T^t ∈ U ∧ Z.Pos (Z.Part A F t)

theorem closed (T : G) (Z : Process) : IsClosed {d | Good T Z d} := by
  apply isClosed_of_closure_subset
  intro d hd U hu W hw L A hA F hF h
  obtain ⟨g,hg,hp⟩ := mem_closure_iff_nhds.mp hd _ (eventually_eventually_nhds.mpr hu)
  exact hp U hg W hw L A hA F hF h

end Katznelson.Lifting
end
