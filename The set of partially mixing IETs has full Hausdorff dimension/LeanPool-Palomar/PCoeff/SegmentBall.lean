module

public import PCoeff.SiteCrossing
public import PCoeff.Costed
public import PCoeff.CylPack

/-! # Ball bounds along arbitrary ordered segments -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Site
variable {D : ι → Site α} {e : ι → ℝ} {x : Choices D} {l : List ι}

variable [DecidableEq ι] [Fintype ι] {B L A : ℝ} {n : ℕ}
  {y : Choices D → Space d} {T : Plane G d}


def follows (T : Plane G d) (rev : Bool) (D : ι → Site α)
    (y : Choices D → Space d) (l : List ι) :=
  ∀ a b : List ι, l = (if rev then b ++ a else a ++ b) →
    ∀ x, y x ∈ T.tile (run D x a)

theorem plane_read (h : Tariff D G p e) (hl : l.Nodup) (ha : exp (∑ i, e i) ≤ A)
    (hB : ∀ i, ((D i).len:ℝ) ≤ B) (h₀ : 0 ≤ B)
    (hL : 0 ≤ L) (hq : L*n ≤ depth D l)
    {rev : Bool} (hy : follows T rev D y l) :
    Plane.ReadsAt (sample D) y T p L B A n := by
  have ht := mul_nonneg hL (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hh : ∃ a b, l = (if rev then b ++ a else a ++ b) ∧
      L*n ≤ depth D a ∧ (depth D a:ℝ) ≤ L*n+B := by
    cases rev
    · exact first_crossing hB h₀ ht hq
    · exact last_crossing hB h₀ ht hq
  obtain ⟨a,b,he,h₁,h₂⟩ := hh
  have hn : a.Nodup := by
    rw [he] at hl
    cases rev
    · exact (List.nodup_append.mp hl).1
    · exact (List.nodup_append.mp hl).2.1
  exact ⟨depth D a,h₁,h₂,fun x ↦ run D x a,h.probability hn ha,hy a b he⟩

def base (T : Plane G d) (p B : ℝ) := inflate d (volumeCharge G p B T.cost)

theorem ball_estimate (h : Tariff D G p e) (hl : l.Nodup)
    (hB : ∀ i, ((D i).len:ℝ) ≤ B) (h₀ : 0 ≤ B) (hT : Tilt G L p)
    (hL : 8*log 2*((d-1:ℕ):ℝ) ≤ L) (hf : T.fast L)
    (hq : L*n ≤ depth D l) {rev : Bool} (hy : follows T rev D y l)
    (ha : base T p B * exp (∑ i, e i) ≤ A) :
    Face (sample D) y (rad n) ((2:ℝ)^n * A) := by
  have hg : 1 ≤ exp (∑ i, e i) := Real.one_le_exp_iff.mpr (Finset.sum_nonneg fun i _ ↦ h.nn i)
  have hlog : 0 ≤ log 2 := by linarith [log2_low]
  have hL₀ : 0 ≤ L := le_trans (by positivity) hL
  have hq' : ∀ j < n, L*j ≤ depth D l :=
    fun j hj ↦ (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) hL₀).trans hq
  have he := T.face hT hg hL hf
    (fun j hj ↦ plane_read h hl le_rfl hB h₀ hL₀ (hq' j hj) hy)
  intro x R hR
  refine (he x R hR).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (by positivity)) (pow_nonneg ((rad_pos _).le.trans hR) _))
  exact le_trans (le_of_eq (by unfold base; unfold inflate; ring)) ha

end Site

end Radial

end PMix.Fixed
