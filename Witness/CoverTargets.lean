module
public import Witness.Target
/-! The two adjacent lags cover all but at most three levels. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

def boundary (q u : ℕ) : Finset ℕ := {q-1,q-2,u-1}

theorem boundary_mass (B : Plan C) {j u : ℕ} (hu : u < C.P j) :
    C.law.real {p | B.level j p.1 ∈ boundary (C.P j) u} ≤ 3/(C.P j : ℝ) := by
  let W := boundary (C.P j) u
  have h : W ⊆ Finset.range (C.P j) := by
    intro a ha
    simp only [W,boundary,Finset.mem_insert,Finset.mem_singleton] at ha
    exact Finset.mem_range.mpr (by omega)
  have hh : W.card ≤ 3 := by
    unfold W boundary
    apply le_trans (Finset.card_insert_le _ _)
    have hm := Finset.card_insert_le (C.P j-2) ({u-1} : Finset ℕ)
    rw [Finset.card_singleton] at hm
    omega

  have hp : MeasurePreserving Prod.fst C.law C.R.measure :=
    measurePreserving_fst (ν := coin)
  change C.law.real (Prod.fst ⁻¹' (B.level j ⁻¹' (W : Set ℕ))) ≤ _
  rw [hp.measureReal_preimage ((B.meas _) (Finset.finite_toSet W).measurableSet).nullMeasurableSet,
    B.mass _ _ h]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

theorem coverage (B : Plan C) {j u : ℕ} (hu : u < C.P j) (t : ℤ)
    (ht : u = 0 ∨ t = (u : ℤ)-C.P j) (p : Point X) :
    B.level j p.1 ∈ boundary (C.P j) u ∨ p ∈ B.Target j u ∨ p ∈ B.Target j t := by
  by_cases hp : B.level j p.1 ∈ boundary (C.P j) u
  · exact Or.inl hp
  right
  have hb := B.bound j p.1
  simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at hp
  by_cases he : u ≤ B.level j p.1
  · left
    exact ⟨by omega,B.level j p.1-u,by omega,by omega⟩
  · right
    exact ⟨by omega,B.level j p.1+C.P j-u,by omega,by omega⟩

def AtLag (B : Plan C) (T : ℕ → Tile) (j n : ℕ) : Prop :=
  ∃ d u, u < C.P j ∧ n = C.P j*d+u ∧ Aligned (B.E j) (T j) (C.radix j) d ∧
    (u = 0 ∨ Aligned (B.E j) (T j) (C.radix j) (d+1))

theorem comparison (hr : SpaceRoom C T ε η) {f : Point X → ℂ} {j n : ℕ} (hf : B.Reads j f)
    (hn : B.AtLag T j n) (z : ℂ) (δ : ℝ) :
    C.law.real (Bad (B.system T) f step 1 (2*δ)) ≤ 3/(C.P j : ℝ) +
      512*C.law.real (Bad (B.system T) f (atTime n) z δ) := by
  obtain ⟨d,u,hu,he,h1,h2⟩ := hn
  let A := Bad (B.system T) f step 1 (2*δ)
  let D := Bad (B.system T) f (atTime n) z δ
  let F := fun t : ℤ => B.Target j t ∩ A
  let W := {p : Point X | B.level j p.1 ∈ boundary (C.P j) u}
  have hL : C.law.real (F u) ≤ 256*C.law.real D :=
    target_estimate hr hf (by omega) h1 z δ
  obtain ⟨t,ht,hR⟩ : ∃ t : ℤ, (u = 0 ∨ t = (u : ℤ)-C.P j) ∧ C.law.real (F t) ≤
      256*C.law.real D := by
    rcases h2 with h2|h2
    · exact ⟨u,Or.inl h2,hL⟩
    · refine ⟨(u : ℤ)-C.P j,Or.inr rfl,target_estimate hr hf ?_ h2 z δ⟩
      rw [Nat.mul_succ]; omega
  have hsub : A ⊆ W ∪ (F u ∪ F t) := by
    intro p hp
    rcases B.coverage hu t ht p with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h,hp⟩)
    · exact Or.inr (Or.inr ⟨h,hp⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have hw : C.law.real W ≤ 3/(C.P j : ℝ) := B.boundary_mass hu
  change _ ≤ _ + 512 * C.law.real D
  linarith [measureReal_union_le (μ := C.law) (F u) (F t)]
end Witness.Tower.Plan
