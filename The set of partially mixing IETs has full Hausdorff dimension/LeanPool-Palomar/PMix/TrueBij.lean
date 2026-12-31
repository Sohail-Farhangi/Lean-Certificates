module

public import PMix.TrueLocate

/-! # Exact bijection between the roof domain and the unit square -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

theorem flat_inj (hx : Normalized x) : InjOn (flatten x) (domain V.width h) := by
  rintro p ⟨i,hi,hy⟩ q ⟨j,hj,hz⟩ hpq
  have hm := (V.flattened hx hi hy).1
  have hn := (V.flattened hx hj hz).1
  have he : (i,⌊p.2⌋₊) = (j,⌊q.2⌋₊) :=
    Classical.byContradiction fun h₀ ↦ disjoint_left.mp
      (V.path.level_disjoint (even_valid _) V.cut (V.floor_short hy)
        (V.floor_short hz) h₀) hm (hpq.symm ▸ hn)
  obtain ⟨rfl,hk⟩ := Prod.mk.inj he
  have h₁ : climb x ⌊p.2⌋₊ p.1 = climb x ⌊q.2⌋₊ q.1 := congrArg Prod.fst hpq
  have h₂ : p.2 - (⌊p.2⌋₊:ℝ) = q.2 - (⌊q.2⌋₊:ℝ) := congrArg Prod.snd hpq
  rw [← hk] at h₁ h₂
  have hh := V.flat_shift (p := p) (q := q) hi hj (V.floor_short hy).le
  rw [h₁,sub_self] at hh
  exact Prod.ext (sub_eq_zero.mp hh.symm) (sub_left_inj.mp h₂)

theorem flat_surj (hx : Normalized x) : SurjOn (flatten x) (domain V.width h) squareUnit := by
  rintro ⟨u,z⟩ ⟨hu,hz⟩
  change u ∈ Ico (0:ℝ) 1 at hu
  change z ∈ Ico (0:ℝ) 1 at hz
  have ht : u ∈ base x := by rwa [base,hx.2]
  obtain ⟨i,m,hm,v,hv,rfl⟩ := V.path.reach (even_valid _) V.cut ht
  have h₀ := add_nonneg (Nat.cast_nonneg (α := ℝ) m) hz.1
  have hf : ⌊(m:ℝ)+z⌋₊ = m := (Nat.floor_eq_iff h₀).mpr
    ⟨le_add_of_nonneg_right hz.1,add_lt_add_right hz.2 _⟩
  refine ⟨(v,(m:ℝ)+z),⟨i,hv,h₀,?_⟩,?_⟩
  · rw [← V.length]
    apply (add_lt_add_right hz.2 (m:ℝ)).trans_le
    exact_mod_cast hm
  simp only [flatten,climb,hf,even_iet,add_sub_cancel_left]

theorem flat_bij (hx : Normalized x) : BijOn (flatten x) (domain V.width h) squareUnit :=
  ⟨V.forward hx,V.flat_inj hx,V.flat_surj hx⟩

end Stage
end PMix.Reversal
