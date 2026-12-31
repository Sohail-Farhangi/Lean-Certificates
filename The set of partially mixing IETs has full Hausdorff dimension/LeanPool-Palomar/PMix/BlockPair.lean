module

public import PMix.Shifted
public import PMix.Filtered

/-! # Consecutive blocks have uniform normalized spectral expansions -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical InnerProductSpace
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


theorem shift_pair (hl : 4*l ≤ P.clock p I) (hu : u < l) :
    let U := rep (evenOrder n) P.norm
    let f := event (P.blockSet p I l)
    let g := event (P.blockSet p I (2*l))
    ⟪U (up u) f - U (up (u+2*l)) f,g⟫_ℂ = (‖f‖^2:ℝ) := by
  dsimp only
  have h₁ : u+l ≤ P.clock p I := by omega
  have h₂ : u+2*l+l ≤ P.clock p I := by omega
  have h₃ : 2*l ≤ P.clock p I := by omega
  have hs : P.shifted p I l u ⊆ P.blockSet p I (2*l) := by
    refine Set.iUnion₂_subset fun a ha y hy ↦ ?_
    have := mem_range.mp ha
    exact Set.mem_iUnion₂.mpr ⟨u+a,mem_range.mpr (by omega),hy⟩
  have hm := event_energy (P.shift_meas h₁)
  rw [← P.shift_eq h₁,LinearIsometryEquiv.norm_map] at hm
  rw [inner_sub_left,P.shift_eq h₁,P.shift_eq h₂,
    event_pair (P.shift_meas h₁) (P.block_meas h₃),
    event_pair (P.shift_meas h₂) (P.block_meas h₃),
    Set.inter_eq_left.mpr hs,Set.disjoint_iff_inter_eq_empty.mp (P.shift_disj h₂ (by omega)),
    measureReal_empty,Complex.ofReal_zero,sub_zero,hm]


theorem filter_pair (hl : 4*l ≤ P.clock p I) :
    let U := rep (evenOrder n) P.norm
    let f := event (P.blockSet p I l)
    let g := event (P.blockSet p I (2*l))
    ‖⟪filtered U l f,g⟫_ℂ‖ = l * ‖f‖^2 := by
  dsimp only
  rw [filtered,sum_inner]
  rw [sum_congr rfl (fun _ ha ↦ P.shift_pair hl (mem_range.mp ha))]
  simp [nsmul_eq_mul]

theorem block_twice (hl : 4*l ≤ P.clock p I) :
    ‖event (P.blockSet p I (2*l))‖^2 = 2*‖event (P.blockSet p I l)‖^2 := by
  have h₁ : l ≤ P.clock p I := by omega
  have h₂ : 2*l ≤ P.clock p I := by omega
  rw [event_energy (P.block_meas h₂),event_energy (P.block_meas h₁),
    P.block_mass h₁,P.block_mass h₂,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

end PMix.Reversal.Chain
