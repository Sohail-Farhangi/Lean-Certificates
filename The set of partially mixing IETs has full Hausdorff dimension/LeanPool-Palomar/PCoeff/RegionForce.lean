module

public import PCoeff.RegionWord
public import PCoeff.RegionWitness

/-! # A wide interval with small drift forces the absolute comparison class -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Region
variable {D H B₀ Q : ℝ}


def volumeLoss (p : Rows (Fin k)) (x f : Fin k → ℝ) (s : ℝ) :=
  share (good p x f s)ᶜ (base x)

def admits (p : Rows (Fin k)) (x z f : Fin k → ℝ) (s : ℝ) (i : Fin k) :=
  ∃ Q : ℝ, 0 ≤ Q ∧ (height p z ⬝ᵥ f) * |p.jump x i| ≤ Q * height p z i ∧
    volumeLoss p x f s + |s| + 2*Q < x i

def multiple (p : Rows (Fin k)) (f : Fin k → ℝ) (i : Fin k) :=
  ∃ m : ℕ, 0 < m ∧ height p f = (m:ℝ) • height p (Pi.single i 1)

theorem forced (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < height p z i)
    (he : admits p x z f s i) : multiple p f i := by
  obtain ⟨Q,hQ,ht,h⟩ := he
  obtain ⟨t,hg,ha,hb⟩ := witness hp hx hQ h
  obtain ⟨U,hu,hf,he⟩ := hg.2.2
  have hh : cost (height p z) U * |p.jump x i| ≤ Q * height p z i := by
    rwa [cost,roof_eq hp he]
  have hi := monotone_word hp hx hz hf (i:=i)
    (by linarith only [hh,mul_le_mul_of_nonneg_right ha (hz i).le])
    (by linarith only [hh,mul_lt_mul_of_pos_right hb (hz i)])
  refine ⟨U.length,List.length_pos_iff.mpr hu,?_⟩
  change row p (vector U - f) = 0 at he
  rw [hi,map_sub,map_smul,sub_eq_zero] at he
  exact he.symm

end Region

end Traverse
end PMix.Fixed
