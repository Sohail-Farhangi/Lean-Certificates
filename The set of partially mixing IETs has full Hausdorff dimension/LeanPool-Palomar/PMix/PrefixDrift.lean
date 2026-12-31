module

public import PMix.PrefixControl
public import PMix.DriftMinimum

/-! # Strict positive mean from a transverse sublevel bound -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {J M N : Square k} {δ : ℝ}

def multiply {ι : Type*} (A : ι → Square k) (w : List ι) : Square k := (w.map A).prod

structure Controlled (J : Square k) (δ : ℝ) (M : Square k) : Prop where
  nonneg : Nonneg M
  big : 1 ≤ size M
  symp : Preserves J M
  spread : Spread ((1 : Row k) ᵥ* M) δ

theorem Controlled.pos (h : Controlled J δ M) : 0 < size M := zero_lt_one.trans_le h.big

variable {ι : Type*} {A : ι → Square k}

theorem multiply_append (A : ι → Square k) (v w : List ι) :
    multiply A (v ++ w) = multiply A v * multiply A w := by
  simp only [multiply,List.map_append,List.prod_append]

theorem strict_drift [NeZero k] [Fintype ι] {p : ι → ℝ} {G : List ι → ℝ} {a : ℝ}
    (hJ : Jᵀ = -J) (hu : IsUnit J) (hδ : 0 < δ)
    (hA : ∀ w, Controlled J δ (multiply A w))
    (high : ∀ C : ℝ, ∃ v, C < second (multiply A v))
    (h : Window.StepMean p G a)
    (hl : BddBelow (Set.range G))
    (hv : ∀ C : ℝ, ∃ K : ℝ, ∀ w, G w < C → second (multiply A w) ≤ K) :
    0 < a := by
  apply h.drift_of_escape hl
  intro C
  obtain ⟨K,hK⟩ := hv C
  obtain ⟨v,hv⟩ := high (undo J δ K K)
  refine ⟨v,?_⟩
  intro w hw
  by_contra! hb
  have h₁ := hK w hw
  have h₂ := hK (v++w) hb
  have ht := (hA (v++w)).pos
  have hs := (hA (v++w)).nonneg.second_ge
  rw [multiply_append] at h₂ ht hs
  apply hv.not_ge
  apply (prefix_bound hJ hu (hA v).symp (hA w).symp hδ (hA v).nonneg
      (hA v).big (hA v).spread (hA w).nonneg (hA w).pos ht).trans
  have hk := (hA w).nonneg.second_ge
  have hf := factor_pos J hδ
  have hK' := hk.trans h₁
  unfold undo
  gcongr

end PMix.Wedge
