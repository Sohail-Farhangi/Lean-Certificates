module

public import PCoeff.FabricCalibrate
public import PMix.ZipWalk

/-! # Transport of the full signed suspension along an induction path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}


open scoped Matrix

theorem chart_walk (C : PMix.Zip.Chart H P d p x (product ℝ l *ᵥ z))
    (ht : Walk p l q) (hp : p.Valid) (hx : Widths l x w)
    (hd : ∀ i, d ≤ w i) : PMix.Zip.Chart H P d q w z := by
  induction ht generalizing x with
  | nil =>
    simpa [product,hx.2] using C
  | @cons p q r e l hs _ ih =>
    obtain ⟨y,hy,hf⟩ := hx
    change PMix.Zip.Chart H P d p x ((e.matrix ℝ * product ℝ l) *ᵥ z) at C
    rw [← Matrix.mulVec_mulVec] at C
    have he : Subtract e (e.matrix ℝ *ᵥ (product ℝ l *ᵥ z)) (product ℝ l *ᵥ z) := by
      constructor
      · rw [e.mul_winner,e.mul_other _ hs.1.symm,add_sub_cancel_right]
      exact fun _ h ↦ (e.mul_other _ h).symm
    exact ih (C.step hs hp hy he ((hd _).trans (PMix.Zip.width_mono hf _))) (hs.valid hp) hf

theorem narrow (C : PMix.Zip.Chart H P d p x z) (hd : u ≤ d) :
    PMix.Zip.Chart H P u p x z :=
  ⟨C.pos,C.above,C.below,C.over,C.along,fun i t ht a ha ↦ C.top i t ht a ⟨ha.1,ha.2.trans hd⟩,
    fun i t ht a ha ↦ C.bottom i t ht a ⟨ha.1,ha.2.trans hd⟩⟩

end Fabric

end PMix.Fixed
