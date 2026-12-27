module

public import Szemeredi.Systems
public import Szemeredi.Rank
public import Szemeredi.Blocks

/-! # Pulling an arbitrary joint action back to the free symbolic model -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Szemeredi
universe u v
variable {k : ℕ} {G : Type u} [Group G] {X : Type v} [MeasurableSpace X]

namespace PSystem
variable (P : PSystem k G X)

open Classical in
/-- The binary name of the event using the action pulled back along φ in each coordinate. -/
def binaryName (φ : Gamma →* G) (A : Set X) (x : X) : ShiftSpace k :=
  fun g => if P.T (φ ∘ g) x ∈ A then true else false

theorem measurable_binaryName (φ : Gamma →* G) {A : Set X} (hA : MeasurableSet A) :
    Measurable (P.binaryName φ A) := by
  classical
  unfold binaryName
  exact Measurable.of_eval fun g =>
    Measurable.ite ((P.mp (φ ∘ g)).measurable hA) measurable_const measurable_const

theorem binaryName_shift (φ : Gamma →* G) (A : Set X) (a : Fin k → Gamma) :
    symShift a ∘ P.binaryName φ A = P.binaryName φ A ∘ P.T (φ ∘ a) := by
  funext x b
  have he : φ ∘ (b * a) = (φ ∘ b) * (φ ∘ a) := by
    ext i
    simp
  simp only [Function.comp_apply, symShift, binaryName]
  rw [he, P.mul]

theorem preimage_binaryName_mainEvent (φ : Gamma →* G) (A : Set X) :
    P.binaryName φ A ⁻¹' mainEvent k = A := by
  have he : φ ∘ (1 : Fin k → Gamma) = 1 := by
    ext i
    simp
  ext x
  simp only [mem_preimage, mainEvent, mem_ofPred_eq, binaryName]
  rw [he, P.one]
  simp

theorem preimage_binaryName_cornerEvent (φ : Gamma →* G) (A : Set X) (g : Gamma) :
    P.binaryName φ A ⁻¹' cornerEvent k g = P.corner A (φ g) := by
  have he (j : Fin (k+1)) : φ ∘ prefixMap j g = prefixMap j (φ g) := by
    ext i
    simp only [Function.comp_apply, prefixMap]
    split <;> simp
  ext x
  simp [corner, cornerEvent, binaryName, he]

/-- Both the mass and every return correlation are preserved by the same name law. -/
theorem binaryName_law (φ : Gamma →* G) {A : Set X} (hA : MeasurableSet A) :
    ∃ ν : ProbabilityMeasure (ShiftSpace k), ShiftInvariant ν ∧
      (ν : Measure _).real (mainEvent k) = P.μ.real A ∧
      ∀ g, (ν : Measure _).real (cornerEvent k g) = P.corr A (φ g) := by
  have hb := P.measurable_binaryName φ hA
  refine ⟨P.μ.toProbabilityMeasure.map (P.binaryName φ A), ?_, ?_, ?_⟩
  · intro a
    have hm := (continuous_symShift a).measurable
    refine ⟨hm, ?_⟩
    change (P.μ.map (P.binaryName φ A)).map (symShift a) = P.μ.map (P.binaryName φ A)
    rw [Measure.map_map hm hb, P.binaryName_shift,
      ← Measure.map_map hb (P.mp _).measurable, (P.mp _).map_eq]
  · change (P.μ.map (P.binaryName φ A)).real (mainEvent k) = _
    rw [Measure.real, Measure.map_apply hb (isClopen_mainEvent k).isClosed.measurableSet,
      P.preimage_binaryName_mainEvent]
    rfl
  · intro g
    change (P.μ.map (P.binaryName φ A)).real (cornerEvent k g) = _
    rw [Measure.real, Measure.map_apply hb (isClopen_cornerEvent k g).isClosed.measurableSet,
      P.preimage_binaryName_cornerEvent]
    rfl

end PSystem

private theorem generators_of_list (l : List G) :
    ∃ f : ℕ → G, (List.range l.length).map f = l := by
  induction l with
  | nil => exact ⟨fun _ => 1, rfl⟩
  | cons a l ih =>
    obtain ⟨f, hf⟩ := ih
    let g : ℕ → G := fun n => Nat.casesOn n a f
    refine ⟨g, ?_⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg (a :: ·) hf

/-- Transfer of a fixed strict threshold through the free group. -/
theorem uniformIPAt {k : ℕ} {δ b : ℝ} (h : WordReturn k δ b) :
    ∃ r : ℕ, 0 < r ∧ ∃ ε : ℝ, b < ε ∧
      ∀ (G : Type u) [Group G] (X : Type v) [MeasurableSpace X]
        (P : PSystem k G X) (A : Set X), MeasurableSet A → δ ≤ P.μ.real A →
          IPstar r {g | ε < P.corr A g} := by
  obtain ⟨r, hr, ε, hε, hν⟩ := uniformRankAt h
  refine ⟨r, hr, ε, hε, ?_⟩
  intro G _ X _ P A hA hm l hl
  obtain ⟨f, hf⟩ := generators_of_list l
  rw [hl] at hf
  obtain ⟨ν, hi, he, hc⟩ := P.binaryName_law (FreeGroup.lift f) hA
  obtain ⟨w, hw, hn, hp⟩ := hν ν hi (he.symm ▸ hm)
  have hs := hw.map f
  rw [hf] at hs
  refine ⟨(w.map f).prod, ⟨w.map f, hs, by simpa using hn, rfl⟩, ?_⟩
  rw [hc, map_list_prod, List.map_map] at hp
  have hfg : (FreeGroup.lift f) ∘ FreeGroup.of = f := funext fun _ => FreeGroup.lift_apply_of
  rw [hfg] at hp
  exact hp

/-- Uniformity in k and the positive lower mass bound, over all groups,
joint actions, probability spaces and measurable events. -/
theorem uniformIP {k : ℕ} (h : IdempotentRecurrence k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (G : Type u) [Group G] (X : Type v) [MeasurableSpace X]
        (P : PSystem k G X) (A : Set X), MeasurableSet A → δ ≤ P.μ.real A →
          IPstar r {g | ε < P.corr A g} := by
  exact uniformIPAt (δ := δ) (b := 0)
    (fun μ hi hm => symbolic_return h μ hi (hδ.trans_le hm))

end Szemeredi
