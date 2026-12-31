module

public import PCoeff.HarborTest
public import PCoeff.LoftMirror

/-! # Short rectangle traces without injectivity of the height map -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}


open PMix.Fixed.Clock Edge Traverse RankBand.Harbor
variable {a : ℝ} {p : Rows (Fin k)} {M : List (Arrow (Fin k))}


open RankBand.Relay.Loft

theorem matched_heads (X : Spot C) (hf : Matched C.row)
    (hi : PMix.Window.Independent X.w) (hu : Gently C u)
    (h : Above C.row X.w X.z f (1-u)) (ha : 0 < a)
    (hb : a ≤ |C.row.jump X.w ⬝ᵥ f| * (height C.row X.z ⬝ᵥ f)) :
    ∃ m : ℕ, (m:ℝ) * |C.row.jump X.w ⬝ᵥ f| ≤
      (toll C + Speed.length C.L) * u ∧
      Paired C.row X.w |C.row.jump X.w ⬝ᵥ f| m := by
  let d := |C.row.jump X.w ⬝ᵥ f|
  have hd : 0 < d := pos_of_mul_pos_left (ha.trans_le hb) (X.time_pos hu h).1.le
  have hx := (slice_normal C.cut X.front).1
  have he := missed_upper C.cut C.standard C.bent C.swept X.front X.rear hu.1 h
  rw [missed_eq C.standard.1 hx rfl] at he
  have hs := drift C.cut C.standard C.bent C.swept hu.1 X.front X.rear h
  let m := ⌊(toll C * u)/d⌋₊ + 1
  have hn : toll C * u < m * d := by
    rw [← div_lt_iff₀ hd,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have ht : 0 < Speed.length C.L := inv_pos.mp (fee_pos C.cut)
  have hg : 0 ≤ toll C * u := mul_nonneg (mul_nonneg ht.le (by positivity)) hu.1
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hg hd.le))
  refine ⟨m,?_,of_rim C.standard.1 hx h.1
    (hf.budget C.standard hx hi
      (fun i ↦ (fee_pos C.cut).trans_le (source_floor C.cut C.standard X.rear i))
      (abs_pos.mp hd) f).1 (he.trans_lt hn)⟩
  dsimp only [m,d] at *
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hl,hs]

theorem matched_trace (X : Spot C) (hf : Matched C.row)
    (hi : PMix.Window.Independent X.w) (hu : Gently C u)
    (h : Above C.row X.w X.z f (1-u)) (ha : 0 < a)
    (hb : a ≤ |C.row.jump X.w ⬝ᵥ f| * (height C.row X.z ⬝ᵥ f)) :
    ∃ m : ℕ, (m:ℝ) * |C.row.jump X.w ⬝ᵥ f| ≤
      (toll C + Speed.length C.L) * u ∧
      Traced C.row X.w X.z |C.row.jump X.w ⬝ᵥ f| m := by
  obtain ⟨m,hm,he⟩ := X.matched_heads hf hi hu h ha hb
  have hz := source_base C.cut C.standard X.rear
  exact ⟨m,hm,traced C.standard (slice_normal C.cut X.front).1 hi hz.1 hz.2 he⟩

end Spot
end Peak.Channeled
end PMix.Fixed
