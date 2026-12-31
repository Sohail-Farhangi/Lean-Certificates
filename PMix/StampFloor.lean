module

public import PMix.TrueReverse

/-! # Coding a floor precisely, including the auxiliary coordinate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

variable {a b : ℕ} {y : ℝ}


theorem flat_floor (hy : y ∈ Ico (0:ℝ) 1) (a : ℕ) :
    ⌊(a:ℝ)+y⌋₊ = a := by
  rw [Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hy.1)]
  exact ⟨le_add_of_nonneg_right hy.1,add_lt_add_right hy.2 _⟩

theorem unflat_floor (hx : Normalized x) {r : ℝ}
    (hr : r ∈ piece (reversal (n+1)).top V.width i)
    (ha : a < (itinerary V.word i).length) (hy : y ∈ Ico (0:ℝ) 1) :
    V.unflat (climb x a r,y) = (r,(a:ℝ)+y) := by
  have hu : (r,(a:ℝ)+y) ∈ domain V.width h := by
    refine ⟨i,hr,add_nonneg (Nat.cast_nonneg _) hy.1,?_⟩
    rw [← V.length i]
    exact (add_lt_add_right hy.2 (a:ℝ)).trans_le (by exact_mod_cast Nat.succ_le_of_lt ha)
  have he := V.left_flat hx hu
  simpa only [flatten,flat_floor hy,add_sub_cancel_left] using he

theorem scan_floor (hx : Normalized x) (H : 0 < total h)
    (ha : a < (itinerary V.word i).length) (hp : p.1 ∈ V.floorSet i a)
    (hy : p.2 ∈ Ico (0:ℝ) 1) :
    (V.scan p).1 ∈ piece (reversal (n+1)).top (total h • V.width) i ∧
      total h * (V.scan p).2 = (a:ℝ)+p.2 := by
  obtain ⟨r,z⟩ := p
  obtain ⟨s,hs,ht⟩ := hp
  change ((evenRows n).iet x)^[a] s = r at ht
  rw [even_iet] at ht
  subst r
  change (V.scan (climb x a s,z)).1 ∈ _ ∧ total h * (V.scan (climb x a s,z)).2 = (a:ℝ)+z
  simp only [scan,Function.comp_apply,V.unflat_floor hx hs ha hy,planeStretch,Prod.map_apply,
    piece_smul H,mul_inv_cancel_left₀ H.ne']
  exact ⟨hs,trivial⟩

end Stage
end PMix.Reversal
