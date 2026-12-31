module

public import PCoeff.CavitySave

/-! # Two-sided sectors and the transverse constraints they retain -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}


def slices (p : Rows (Fin k)) (i : Fin k) (f g : Fin k → ℕ) :=
  {z ∈ chest (radius g f) | |position p.top z i| ≤ radius g f i ∧
    ∀ m, 0 < f m → |position p.top z m| ≤ radius g f m ∧
      |position p.bottom z m| ≤ radius g f m}

def sector (p : Rows (Fin k)) (i : Fin k) (f g : Fin k → ℕ) :=
  chest (radius f g) ×ˢ slices p i f g

theorem crude (p : Rows (Fin k)) (i : Fin k) (f g : Fin k → ℕ) :
    volume (sector p i f g) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^0) := by
  rw [← smaller_volume f g i 0]
  apply measure_mono
  rintro a ⟨ha,hb⟩
  have he : smallerBox f g i 0 = radius g f := by funext m; simp [smallerBox]
  exact ⟨ha,he.symm ▸ hb.1⟩

theorem gain (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hf : f i = 0) (hc : ∀ m, 0 < f m → g m = 0) (hh : k*N₀ < f m) :
    volume (sector p i f g) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^N₀) := by
  obtain ⟨a,b,ha,hb,he⟩ := reach_gap hp ho hh hf
  have hs : N₀ + f b + g a ≤ f a + g b := by rw [hc _ ha]; omega
  rcases he with he|he
  · exact save hs he _ (fun _ hz ↦ hz.1) (fun _ hz ↦ (hz.2.2 a ha).1)
  exact save hs he _ (fun _ hz ↦ hz.1) (fun _ hz ↦ (hz.2.2 a ha).2)

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
