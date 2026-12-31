module

public import PMix.Portion
public import PMix.TileReturn

/-! # Size estimates for a regular path of genuine towers -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree Matrix Filter Topology
open scoped Matrix
namespace PMix.Reversal

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

structure Chain (x : Row (n+2)) (D : Settings A) (δ σ : ℝ) (h : Row (n+2)) (ω : ℕ → ι)
    where
  norm : Normalized x
  positive : 0 < σ
  regular : Regular D δ h ω
  level : ∀ b : ℕ, Stage x (height A h ω b) σ
  refine_next : ∀ b, (level b).Refines (level (b+1))

namespace Chain

variable (P : Chain x D δ σ h ω)

def mesh (b : ℕ) := total (P.level b).width

def clock (b : ℕ) (i : Fin (n+2)) := (itinerary (P.level b).word i).length

theorem clock_eq (b : ℕ) (i : Fin (n+2)) :
    (P.clock b i:ℝ) = height A h ω b i := (P.level b).length _

theorem mesh_zero : Tendsto P.mesh atTop (𝓝 0) := by
  have hd := P.regular.rich.pos
  refine squeeze_zero (fun b ↦ (P.level b).positive 0 |>.le.trans ((P.level b).le_total 0))
    (fun b ↦ ?_) ((scales_top P.regular).const_mul_atTop hd).inv_tendsto_atTop
  have he := P.regular.at_height b
  change P.mesh b ≤ (δ * total (height A h ω b))⁻¹
  rw [← one_div,le_div_iff₀ (mul_pos hd he.pos),mul_comm]
  exact (P.level b).le_area P.norm he

theorem clock_top (j : ℕ → Fin (n+2)) :
    Tendsto (fun b ↦ P.clock b (j b)) atTop atTop := by
  refine tendsto_atTop.2 fun N ↦ ?_
  have ht := (scales_top P.regular).const_mul_atTop P.regular.rich.pos
  filter_upwards [ht.eventually (eventually_ge_atTop (N:ℝ))] with b hb
  rw [← Nat.cast_le (α := ℝ),P.clock_eq]
  exact hb.trans ((P.regular.at_height b).spread _)

end Chain

theorem chain_exists (hx : x ∈ regularParameters n) :
    ∃ m : ℕ, ∃ A : Fin m → Square (n+2), ∃ D : Settings A, ∃ δ σ h ω,
      Nonempty (Chain x D δ σ h ω) := by
  obtain ⟨U,δ,D,ω,hw,rfl⟩ := hx
  exact ⟨U.L.m,U.family.A,D,δ,U.family.δ,U.family.initialHeight,ω,
    ⟨U.family.normalized ω,U.family.H.positive,hw,U.stage ω,U.refines ω⟩⟩

end PMix.Reversal
