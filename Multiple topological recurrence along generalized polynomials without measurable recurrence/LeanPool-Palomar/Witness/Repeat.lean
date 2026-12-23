module
public import Witness.Assembly
public import Witness.Strong
/-! Repeating a good word; no divisibility of the radix by the
length of the word is needed. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter Finset

theorem via_along {T : ℕ → Tile} {P : ℕ → ℕ} {p : ℕ → Prop}
    (h : ∀ᶠ j in atTop, ∀ d ∈ (T j).moves, p (P j * d)) :
    ∀ᶠ n in via (along T P), p n := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h
  refine via_iff.mpr ⟨(range J).sup (fun j => P j * (T j).len) + 1, ?_⟩
  rintro _ hn ⟨j,d,hd,rfl⟩
  by_cases hj : J ≤ j
  · exact hJ j hj d hd
  have hu := (Nat.mul_le_mul_left (P j) ((T j).small d hd).2.le).trans
    (le_sup (f := fun i => P i * (T i).len) (mem_range.mpr (lt_of_not_ge hj)))
  omega

/-- All pairs of a column from C and a row from R. -/
def grid (L : ℕ) (C R : Finset ℕ) : Finset ℕ :=
  (C ×ˢ R).image (fun z => L*z.1 + z.2)

theorem grid_card {L : ℕ} {C R : Finset ℕ} (hr : R ⊆ range L) :
    (grid L C R).card = C.card * R.card := by
  unfold grid
  rw [card_image_of_injOn,card_product]
  rintro ⟨i,j⟩ ha ⟨i',j'⟩ hb eq
  have h := mem_range.mp (hr (mem_product.mp ha).2)
  have h' := mem_range.mp (hr (mem_product.mp hb).2)
  change j < L at h
  change j' < L at h'
  change L*i+j = L*i'+j' at eq
  have er := congrArg (· % L) eq
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt h'] at er
  have ec := Nat.eq_of_mul_eq_mul_left (show 0 < L by omega)
    (show L*i = L*i' by omega)
  exact Prod.ext ec er

theorem grid_bound {L i j r : ℕ} (hi : i < r) (hj : j < L) :
    L*i+j < L*r := by
  exact lt_of_lt_of_le (Nat.add_lt_add_left hj (L*i))
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)

namespace Tile
variable (T : Tile)
def copies (r : ℕ) := grid T.len (range (r / T.len)) T.good
def color (i : ℕ) := T.bit (i % T.len)

theorem copies_lt {i r : ℕ} (hi : i ∈ T.copies r) : i < r := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hi
  obtain ⟨ha,hb⟩ := mem_product.mp h
  exact (grid_bound (mem_range.mp ha) (mem_range.mp (T.inside hb))).trans_le
    (Nat.mul_div_le r T.len)

theorem copies_flip {i r d : ℕ} (hi : i ∈ T.copies r) (hd : d ∈ T.moves) :
    i+d < r ∧ T.color (i+d) = T.color i + 1 ∧ (i+d) / T.len = i / T.len := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hi
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have h1 : b < T.len := mem_range.mp (T.inside hb)
  obtain ⟨h2,he⟩ := T.flip b hb d hd
  change T.len*a+b+d < r ∧ T.color (T.len*a+b+d) = T.color (T.len*a+b)+1 ∧
    (T.len*a+b+d)/T.len = (T.len*a+b)/T.len
  rw [Nat.add_assoc]
  refine ⟨(grid_bound (mem_range.mp ha) h2).trans_le (Nat.mul_div_le r T.len),?_,?_⟩
  · simpa only [color,Nat.mul_add_mod,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] using he
  · simp only [Nat.mul_add_div (show 0 < T.len by omega),Nat.div_eq_of_lt h1,Nat.div_eq_of_lt h2]

theorem copies_many {ε : ℝ} {r : ℕ} (ha : Accurate T ε) (he : 0 < ε)
    (hr : (T.len : ℝ) < ε*r) :
    (1-2*ε) * r < ((T.copies r).card : ℝ) := by
  unfold Accurate at ha
  rw [copies,grid_card T.inside,card_range,Nat.cast_mul]
  have hq : (T.len : ℝ) * (↑(r / T.len) : ℝ) ≤ r := by exact_mod_cast Nat.mul_div_le r T.len
  have hmod : (r % T.len : ℕ) < T.len := Nat.mod_lt _ (lt_of_lt_of_le (by decide) T.bound)
  have heq : (T.len : ℝ) * (↑(r / T.len) : ℝ) + ↑(r % T.len) = r := by
    exact_mod_cast Nat.div_add_mod r T.len
  have hl : (↑(r % T.len) : ℝ) < T.len := by exact_mod_cast hmod
  linarith [mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg (α := ℝ) (r / T.len)),
    mul_le_mul_of_nonneg_left hq he.le]

end Tile
end Witness
