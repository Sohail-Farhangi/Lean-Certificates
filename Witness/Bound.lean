module
public import Witness.Finite
/-! A uniform, finite initial segment suffices for each shape bound.
The index n of the initial segment is chosen before the coefficients,
the coloring, and the integer inputs. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter Finset

variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}

def Solves (g : Gauge L) (l : ℕ → L) (v : L) (δ γ : ℝ) {k : ℕ} (u : Fin k → Shape)
    (r N : ℕ) : Prop :=
  ∀ (a : ℕ → ℤ) (f : Fin k → Phase), (∀ i, (u i).names (f i)) →
    ∀ c : ℤ → Fin r, ∃ E ⊆ range N, RightBlock g l ∅ v δ E ∧
      ∃ y, ∀ i, Handles γ c y (total a E) (f i)

theorem finite_bound (graphs : Graphs g) (hl : Rich g l) (v : L)
    {δ γ : ℝ} (hd : 0 < δ) (hg : 0 < γ) {k : ℕ} (u : Fin k → Shape) (r : ℕ) :
    ∃ N, Solves g l v δ γ u r N := by
  classical
  by_contra contra
  unfold Solves at contra
  push Not at contra
  choose a f hf c bad using contra
  have _ : Nonempty (Fin r) := ⟨c 0 0⟩
  let F := fun (i : Fin k) (j : ℕ) => f j i
  have hF : ∀ p ∈ Set.range F, LiftCentered p := by
    rintro _ ⟨i,rfl⟩
    exact Shape.lift (a := u i) fun j => hf j i
  obtain ⟨col,hc⟩ := varying_palette c
  obtain ⟨E,hE,y,hy⟩ := uniform graphs hl (samples_regular a)
    (Set.finite_range F) hF v hd hg col
  obtain ⟨m,hm⟩ := exists_nat_subset_range E
  have htail : ∀ᶠ j in horizon, E ⊆ range j :=
    ((eventually_ge_atTop m).filter_mono horizon_le).mono fun _ e => hm.trans (range_mono e)
  induction y using Germ.inductionOn with
  | h y =>
    have ok : ∀ᶠ j in horizon, ∀ i, Handles γ (c j) ⌊y j⌋ (total (a j) E) (f j i) := by
      refine eventually_all.mpr ?_
      intro i
      have H := hy (F i) ⟨i,rfl⟩
      exact handles_eventually hc y (fun j => total (a j) E) (F i) H.1 H.2
    obtain ⟨j,hj,hj'⟩ := (htail.and ok).exists
    obtain ⟨i,hi⟩ := bad j E hj hE ⌊y j⌋
    exact hi (hj' i)

end Witness
