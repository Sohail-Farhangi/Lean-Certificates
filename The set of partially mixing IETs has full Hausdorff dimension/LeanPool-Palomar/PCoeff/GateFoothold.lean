module

public import PCoeff.GateSafe
public import PCoeff.GateChain

/-! # Linear hit density from a short growing prefix and a free suffix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


variable {F : ℕ → Square k} {H : ℕ → Row k} {ω : ℕ → ι} {e L : ℕ} {η : ℝ}

theorem foothold [NeZero k] (hd : 0 < δ) (hc : 0 < c)
    (hη : η+B*η < 1) (hl : n ≤ m)
    (hx : Direction δ x)
    (hu : Admissible δ M) (hs : Stretch (B^(m/L)) M)
    (hw : M = multiply A (segment ω (e-m/L) (m/L)))
    (he : H e = x ᵥ* M)
    (h₀ : ‖t • H e‖ ≤ exp (c*m))
    (h₁ : 4 * k * (B^(m/L))^2 < δ * (|t| * total (H e)) * second (chain F n))
    (ha : ∀ i < n, Admissible δ (F i))
    (hg : ∀ i < n, Stretch B (F i) ∧ LatticeAction (F i))
    (h : ∀ i < n, H (e+i+1) = H (e+i) ᵥ* F i)
    (hp : passes A B c L ω m e F n) :
    c*m < ((hits H η t e n).card:ℝ) := by
  by_contra! hj
  let z := snap (t • H (e+n))
  let W := chain F n
  let v := normal W z
  have hv : Slab W z v := normal_ok (chain_adm ha).nonneg (chain_big ha) z
  have hb : v ≠ 0 := by
    intro hh
    have ht := hv.1
    rw [hh,norm_zero,mul_zero] at ht
    have hz : 0 < total (H e) := he.symm ▸ (hx.image hu).pos
    exact h₁.not_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity) ht).trans (by positivity))
  have hg' : Signed (M *ᵥ v) := hw.symm ▸ hp v
    (mem_image.mpr ⟨z,reachable F hc hη hl h₀ hg h hj,rfl⟩) hb
  have hz : ‖z - (t • (x ᵥ* M)) ᵥ* W‖ ≤ 1 := by
    rw [← he,smul_vecMul,show H e ᵥ* W = H (e+n) from (propagate h).symm]
    exact err _
  rw [he] at h₁
  exact escape hd hx hu hs hv h₁ hz hg'

end PMix.Window.Gate
