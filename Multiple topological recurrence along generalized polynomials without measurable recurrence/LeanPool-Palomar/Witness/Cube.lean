module
public import Witness.Telescope
public import Witness.Majority
/-! The large subset of the cube is chosen once, not separately for each shift. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter Finset

def Retained (l : ℕ → Mask) (δ : ℝ) (N : ℕ) : Set Block :=
  {E | E ⊆ range N ∧ RightBlock gauge l ∅ full δ E}
theorem retained_finite (l : ℕ → Mask) (δ : ℝ) (N : ℕ) : (Retained l δ N).Finite :=
  (finite_toSet (range N).powerset).subset fun _ h => mem_powerset.mpr h.1

theorem cube (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (l : ℕ → Mask) (N : ℕ),
    ∃ (h : ℕ) (G : Finset (Word h)), (1-ε) * mass (Cell h) < (G.card : ℝ) ∧
      ∀ E ∈ Retained l δ N, ∀ x ∈ G, ∀ y : Word h,
        (∀ j, y j = x j + (lab l E).val j.val) → majorityBit y = majorityBit x + 1 := by
  obtain ⟨a,H,ha,hH,hlarge⟩ := majority he
  let δ := a/(2*H)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro l N
  have ev : ∀ᶠ h : ℕ in atTop, ∀ E ∈ Retained l δ N,
      ∃ b : Path, (∀ i, (lab l E - full).val i = traceAt b (h+1) i) ∧ cost b (h+1) ≤ δ :=
    (eventually_all_finite (retained_finite l δ N)).mpr fun _ h => h.2.2.2
  obtain ⟨h,hg,hb⟩ := (hlarge.and ev).exists
  refine ⟨h,sound h a H,hg,?_⟩
  intro E hE x hx y hy
  obtain ⟨b,ht,hc⟩ := hb E hE
  apply certified_flip ha hH hx b hc
  intro j
  rw [hy,← ht]
  change x j + (lab l E).val j.val = x j + ((lab l E).val j.val - 1) + 1
  abel
end Witness
