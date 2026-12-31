module

public import PCoeff.MosaicRepeat

/-! # The measure of any integral number of periods -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


theorem shifted_repeat (hg : G ⊆ Ico 0 d) (hd : 0 < d)
    (ha : 0 ≤ a) (b : ℕ) :
    a+b*d ∈ repeatSet d G ↔ a ∈ repeatSet d G := by
  obtain ⟨j,u,hu,rfl⟩ := select_period hd ha
  rw [show u+j*d+b*d = u+((j+b:ℕ):ℝ)*d by push_cast; ring,
    mem_repeat hg hu,mem_repeat hg hu]

theorem mass_period (hg : G ⊆ Ico 0 d) (hd : 0 < d) (hm : MeasurableSet G)
    (m : ℕ) :
    mass (repeatSet d G) (m*d) = m * share G (Ico 0 d) := by
  induction m with
  | zero => simp [mass_zero]
  | succ m ih =>
    have hh : mass (repeatSet d G) (d+m*d) - mass (repeatSet d G) (m*d) =
        share G (Ico 0 d) := by
      rw [mass_diff (measurable_repeat d hm) (by positivity) (le_add_of_nonneg_left hd.le)]
      have he := translate (G := G) (F := repeatSet d G) (c := (m:ℝ)*d)
        (a := 0) (b := d) (fun _ ht ↦ mem_repeat hg ht m)
      rwa [zero_add] at he
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_*d) d]
    linarith only [ih,hh]

theorem full_period (hg : G ⊆ Ico 0 d) (hd : 0 < d) (hm : MeasurableSet G)
    (ha : 0 ≤ a) (m : ℕ) :
    share (repeatSet d G) (Ico a (a+m*d)) = m * share G (Ico 0 d) := by
  have h := measurable_repeat d hm
  have he := drift (c := (m:ℝ)*d) h h le_rfl (by positivity) ha
    (fun _ ht ↦ shifted_repeat hg hd ht.1 m)
  rw [zero_add,mass_period hg hd hm,mass_zero] at he
  rw [← mass_diff h ha (le_add_of_nonneg_right (by positivity))]
  linarith only [he]

end Mosaic

end PMix.Fixed
