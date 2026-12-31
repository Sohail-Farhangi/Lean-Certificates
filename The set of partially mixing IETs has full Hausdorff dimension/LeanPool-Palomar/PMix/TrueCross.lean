module

public import PMix.TrueSource

/-! # Crossing a roof is an exact identity on the old square -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

theorem flatten_return {u y : ℝ} (hy : 0 ≤ y)
    (hu : u ∈ piece (reversal (n+1)).top V.width i) :
    flatten x (u,h i+y) = flatten x ((reversal (n+1)).iet V.width u,y) := by
  have he := (V.path.excursion (even_valid _) V.cut hu).arrival
  rw [even_iet] at he
  rw [← V.length,add_comm _ y,flatten_shift _ hy,← he]
  simp only [toss,flatten,Prod.map_apply,id_eq,climb,← Function.iterate_add_apply,
    Nat.add_comm (itinerary V.word i).length ⌊y⌋₊]

theorem scaled_return (H : 0 < total h) {u y : ℝ} (hy : 0 ≤ y)
    (hu : u ∈ piece (reversal (n+1)).top V.width i) :
    source x (total h) (total h*u,unitHeight h i+y) =
      source x (total h) ((reversal (n+1)).iet (total h • V.width) (total h*u),y) := by
  rw [(reversal_valid _).iet_smul H V.positive hu]
  simp only [source,unitHeight,Pi.smul_apply,smul_eq_mul,mul_add,inv_mul_cancel_left₀ H.ne',
    mul_inv_cancel_left₀ H.ne']
  exact V.flatten_return (mul_nonneg H.le hy) hu

theorem source_return (H : 0 < total h) {u y : ℝ} (hy : 0 ≤ y)
    (hu : u ∈ piece (reversal (n+1)).top (total h • V.width) i) :
    source x (total h) (u,unitHeight h i+y) =
      source x (total h) ((reversal (n+1)).iet (total h • V.width) u,y) := by
  have hm := mul_inv_cancel_left₀ H.ne' u
  have ht := (piece_smul H).mp (hm.symm ▸ hu :
    total h * ((total h)⁻¹*u) ∈ piece (reversal (n+1)).top (total h • V.width) i)
  simpa only [hm] using V.scaled_return H hy ht

end Stage
end PMix.Reversal
