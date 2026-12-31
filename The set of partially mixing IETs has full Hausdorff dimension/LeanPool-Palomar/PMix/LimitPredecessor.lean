module

public import PMix.FigureRows

/-! # Uniform bounds on a normalized penultimate height row -/
@[expose] public section
noncomputable section
namespace PMix.Window
open PMix.Wedge PMix.Tree Matrix Set Filter
open scoped Matrix Topology

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

theorem one_height (A : ι → Square k) (h : Row k) (ω : ℕ → ι) (b : ℕ) :
    height A h ω (b+1) = height A h ω b ᵥ* A (ω b) := by
  rw [height_add]
  simp [segment,word,multiply]

theorem predecessor_bounds (r : Regular D δ h ω) (b : ℕ) :
    (total (height A h ω (b+1)))⁻¹ • height A h ω b ∈
      Icc (fun _ ↦ δ / D.B) (1 : Row k) := by
  let y := height A h ω b
  let z := height A h ω (b+1)
  have hy : Direction δ y := r.at_height b
  have hz : Direction δ z := r.at_height (b+1)
  have ha : total y ≤ total z := by
    dsimp only [z,y]
    rw [one_height]
    exact (r.rich.adm _).inc hy.nonneg
  have hb : total z ≤ D.B * total y := by
    dsimp only [z,y]
    rw [one_height]
    exact (D.stretch _).grows y hy.nonneg
  have hp := (D.stretch (ω b)).pos
  constructor
  · intro i
    change δ / D.B ≤ (total z)⁻¹ * y i
    rw [le_inv_mul_iff₀ hz.pos]
    apply le_trans _ (hy.spread i)
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hb r.rich.pos.le]
  intro i
  change (total z)⁻¹ * y i ≤ 1
  rw [inv_mul_le_iff₀ hz.pos,mul_one]
  exact (Finset.single_le_sum (fun j _ ↦ hy.nonneg j) (Finset.mem_univ i)).trans ha

end PMix.Window
