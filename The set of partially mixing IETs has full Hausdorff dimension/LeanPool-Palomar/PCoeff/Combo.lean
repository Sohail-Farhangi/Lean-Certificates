module

public import PCoeff.Stall
public import PCoeff.Volumes

/-! # Block concatenation along the orbit and its volume consequence -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}

variable {G : Gauge ι} {L : ℝ → Window ι X} {c : ℝ}
open Pressure.Gauge

omit [MeasurableSpace X] in
theorem append_block (W : Window ι X) (x : X) (l : ℤ) (m n : ℕ) :
    Fin.append (block W m l x) (block W n (l+m) x) = block W (m+n) l x := by
  funext a
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
  · simp [block]
  simp [block,add_assoc]

omit [MeasurableSpace X] in
theorem cyl_block (W : Window ι X) (n : ℕ) (l : ℤ) (E : Set (Word ι n)) :
    Cylinder W.letters l (l+n-1) (block W n l ⁻¹' E) := by
  intro x y h hx
  have he : block W n l x = block W n l y := by
    funext i
    exact h _ (by omega) (by omega)
  change block W n l y ∈ E
  rwa [← he]

def stalls (G : Gauge ι) (W : Window ι X) (c : ℝ) (l : ℤ) (n : ℕ) :=
  block W n l ⁻¹' G.stall c n

omit [MeasurableSpace X] in
theorem stalls_add (G : Gauge ι) (W : Window ι X) (c : ℝ) (l : ℤ) (m n : ℕ) :
    stalls G W c l (m+n) ⊆ stalls G W c l m := by
  intro x hx
  change block W (m+n) l x ∈ G.stall c (m+n) at hx
  rw [← append_block] at hx
  exact G.head_stall _ _ hx

theorem Volumes.combo (V : Volumes μ G L) (u : ℝ)
    {n m : ℕ} {F : Set (Word ι m)} (hc : MeasurableSet (stalls G (L u) c 0 (n+m)))
    (hF : ∀ a : Word ι n, ∀ b ∈ F, Fin.append a b ∉ G.stall c (n+m)) :
    G.mass (G.stall c n) G.b * G.mass F G.b ≤
      V.hi * (μ.real (stalls G (L u) c 0 n) - μ.real (stalls G (L u) c 0 (n+m))) := by
  let E : Set (Word ι (n+m)) :=
    {w | cut w n (by omega) ∈ G.stall c n ∧ w ∉ G.stall c (n+m)}
  rw [← measureReal_sdiff (stalls_add G (L u) c 0 n m) hc]
  refine le_trans (G.mass_lower (J := E) (right_mem_Icc.mpr G.ab.le) ?_) (V.above u _ 0 E)
  intro a ha b hb
  refine ⟨?_,hF a b hb⟩
  have he : cut (Fin.append a b) n (by omega) = a := funext (fun i ↦ Fin.append_left a b i)
  rwa [he]

end Rare
end PMix.Fixed
