module

public import PMix.TrueScale

/-! # The inverse chart on the whole nonnegative half-strip -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

def toss (x : Row (n+2)) (k : ℕ) : Plane → Plane := Prod.map (climb x k) id

theorem toss_mp (hx : Normalized x) (k : ℕ) :
    MeasurePreserving (toss x k) (μ.prod μ) (μ.prod μ) :=
  ((exchange_preserves (evenOrder n) hx).iterate k).prod (MeasurePreserving.id _)

theorem floor_add {y : ℝ} (hy : 0 ≤ y) (k : ℕ) : ⌊y+(k:ℝ)⌋₊ = ⌊y⌋₊ + k := by
  rw [Nat.floor_eq_iff (by positivity),Nat.cast_add]
  constructor <;> linarith [Nat.floor_le hy,Nat.lt_floor_add_one y]

theorem flatten_shift (u : ℝ) {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    flatten x (u,y+k) = toss x k (flatten x (u,y)) := by
  simp only [toss,flatten,climb,Prod.map_apply,id_eq,floor_add hy,Nat.cast_add]
  rw [Nat.add_comm ⌊y⌋₊ k,Function.iterate_add_apply]
  congr 1
  ring

def source (x : Row (n+2)) (s : ℝ) (p : Plane) := flatten x (s⁻¹*p.1,s*p.2)

theorem source_shift (u : ℝ) {y s : ℝ} (hs : 0 < s) (hy : 0 ≤ y) (k : ℕ) :
    source x s (u,y+s⁻¹*k) = toss x k (source x s (u,y)) := by
  simp only [source,mul_add,mul_inv_cancel_left₀ hs.ne',flatten_shift _
    (mul_nonneg hs.le hy)]

end PMix.Reversal
