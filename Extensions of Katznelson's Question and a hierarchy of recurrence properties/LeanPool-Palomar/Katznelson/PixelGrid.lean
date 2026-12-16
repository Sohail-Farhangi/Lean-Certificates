module
public import Katznelson.RowsReal

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M p U : ℕ}

abbrev Off (n U : ℕ) := Fin n → Fin (2*U+1)
def decode (v : Off n U) : Shift n := fun j => (v j).val - (U:ℤ)

theorem encode {d : Shift n} (h : bounded U d) :
    ∃ v : Off n U, decode v = d := by
  have hh := fun j => abs_le.mp (h j)
  refine ⟨fun j => ⟨(d j + U).toNat,by have := hh j; omega⟩,?_⟩
  funext j
  simp only [decode]
  have := hh j
  omega

theorem decode_bound (v : Off n U) : bounded U (decode v) := by
  intro j
  have := (v j).isLt
  rw [decode,abs_le]
  omega

def read (c : Fin (M*p)) : ℝ := c.val / (M:ℝ)

theorem snapshot (hm : 0 < M) (hp : 0 < p) (x : ℝ) :
    ∃ c : Fin (M*p), Aligned p x (read c) (1/(M:ℝ)) := by
  let z := ⌊x*M⌋
  let a := (M:ℤ)*p
  have ha : 0 < a := by unfold a; positivity
  have h0 := Int.emod_nonneg z ha.ne'
  have h1 := Int.emod_lt_of_pos z ha
  let c : Fin (M*p) := ⟨(z%a).toNat,by unfold a at *; omega⟩
  have hc : (c.val:ℤ) + (z/a) * a = z := by
    rw [mul_comm (z/a) a]
    unfold c
    simp only [Int.toNat_of_nonneg h0]
    exact Int.emod_add_mul_ediv _ _
  have he : (c.val:ℝ) + (↑(z/a):ℝ) * ((M:ℝ)*p) = z := by
    unfold a at *
    exact_mod_cast hc
  have hz : |x*M-(z:ℝ)| ≤ 1 := by
    rw [abs_le]
    have := Int.floor_le (x*M)
    have := Int.lt_floor_add_one (x*M)
    unfold z
    constructor <;> linarith
  refine ⟨c,z/a,?_⟩
  have hm' : 0 < (M:ℝ) := by positivity
  rw [le_div_iff₀ hm',← abs_of_pos hm',← abs_mul,read,sub_mul,sub_mul]
  rw [div_mul_cancel₀ _ hm'.ne']
  rwa [show x*M-c.val-↑(z/a)*p*M = x*M-(z:ℝ) by linarith]

end Katznelson.FiniteRotation.Table
end
