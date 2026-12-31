module

public import PMix.BlockEvent

/-! # Consecutive blocks have uniform normalized spectral expansions -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


theorem recover_block (hp : p ≤ q) (hl : l ≤ P.clock p I) :
    event (P.blockSet p I l) =
      ∑ J, ∑ v ∈ P.parts.block p q l J I, rep (evenOrder n) P.norm (up (v+0))
        (event ((P.level q).floorSet J 0)) := by
  rw [P.block_event hl]
  refine (sum_congr rfl fun a ha ↦ P.recover hp ((mem_range.mp ha).trans_le hl)).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun J _ ↦ ?_
  rw [P.parts.block_sum hp hl,sum_comm]
  simp only [Nat.add_zero]

theorem wide_entry (hp : p ≤ q) (hl : l ≤ P.clock p I) (t : ℝ) (J : Fin (n+2)) :
    ∑ v ∈ P.parts.block p q l J I, Tower.phase (t*v) =
      (P.clock q J:ℂ) * P.parts.wide p l t q J I / ((1:ℕ):ℂ) := by
  rw [Nat.cast_one,div_one]
  exact P.parts.wide_entry hp hl t J

def expansion_block (hp : p ≤ q) (hl : l ≤ P.clock p I) (t : ℝ) :
    Tower.FloorExpansion (fun j ↦ rep (evenOrder n) P.norm (up j)) t
      (event (P.blockSet p I l)) (P.parts.wide p l t q) where
  initial := I
  initialHeight := 1
  height_pos := Nat.one_pos
  offset := 0
  height := P.clock q
  bottom := fun J ↦ event ((P.level q).floorSet J 0)
  occ := fun J ↦ P.parts.block p q l J I
  pulse := (P.level q).pulse P.norm
  area := (P.level q).pulse_area P.norm
  row := fun J ↦ P.wide_entry hp hl t J
  recover := P.recover_block hp hl

theorem expands_block (hl : l ≤ P.clock p I) :
    Expands (height A h ω) (P.parts.wide p l) p (fun j ↦ rep (evenOrder n) P.norm (up j))
      (event (P.blockSet p I l)) := by
  intro q hq t
  exact ⟨P.expansion_block hq hl t,P.clock_high q,fun x J ↦ P.wide_entry hq hl x J⟩

end PMix.Reversal.Chain
