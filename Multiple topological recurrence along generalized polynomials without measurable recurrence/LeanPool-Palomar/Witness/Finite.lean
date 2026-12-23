module
public import Witness.Uniform
public import Witness.Shape

/-! Return from a coloring of germs to a single (standard) finite stage. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter Finset

def total (a : ℕ → ℤ) (E : Block) : ℤ := ∑ i ∈ E, a i
def samples (a : ℕ → ℕ → ℤ) : Inputs := fun E => Germ.ofFun fun j => total (a j) E

theorem samples_regular (a : ℕ → ℕ → ℤ) : Regular (samples a) := by
  have e : eval ints (samples a) =
      fun E : Block => ∑ i ∈ E, (Germ.ofFun (fun j => (a j i : ℝ)) : Far ℝ) := by
    funext E
    change (Germ.ofFun (fun j => (total (a j) E : ℝ)) : Far ℝ) = _
    have h : (fun j => (total (a j) E : ℝ)) = ∑ i ∈ E, (fun j => (a j i : ℝ)) := by
      funext j
      simp [total,Finset.sum_apply]
    rw [h]
    exact map_sum (Germ.coeAddHom horizon) _ _
  unfold Regular
  rw [e]
  exact ⟨by simp, 1, Deg.sum _⟩

def Handles {C : Type} (γ : ℝ) (c : ℤ → C) (y t : ℤ) (f : Phase) : Prop :=
  |f t - rnd (f t)| < γ ∧ ∀ m : ℤ, f t = m → c (y+m) = c y

theorem varying_palette {C : Type} [Finite C] (c : ℕ → ℤ → C) :
    ∃ col : Far ℝ → C, ∀ f : ℕ → ℝ, ∀ᶠ j in horizon, c j ⌊f j⌋ = col f := by
  obtain ⟨d,hd⟩ := lift_palette (fun a : ℕ × ℝ => c a.1 ⌊a.2⌋)
  exact ⟨fun x => d (Germ.map₂ Prod.mk (Germ.ofFun id) x),
    fun f => hd (fun j => (j,f j))⟩

theorem handles_eventually {C : Type} {c : ℕ → ℤ → C} {col : Far ℝ → C}
    (hc : ∀ f : ℕ → ℝ, ∀ᶠ j in horizon, c j ⌊f j⌋ = col f)
    {γ : ℝ} (y : ℕ → ℝ) (t : ℕ → ℤ) (f : Vector)
    (he : CloseZ γ (Germ.ofFun (fun j => f j (t j))))
    (hm : col ((Germ.ofFun y : Far ℝ) + (Germ.ofFun (fun j => f j (t j)) : Far ℝ)) = col y) :
    ∀ᶠ j in horizon, Handles γ (c j) ⌊y j⌋ (t j) (f j) := by
  filter_upwards [Germ.liftPred_coe.mp he,hc y,hc (fun j => y j + f j (t j))] with j hj hy hz
  refine ⟨hj,?_⟩
  intro m h
  have hx := hz.trans (hm.trans hy.symm)
  rwa [h,Int.floor_add_intCast] at hx
end Witness
