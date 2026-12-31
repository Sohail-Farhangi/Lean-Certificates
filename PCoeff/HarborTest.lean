module

public import PCoeff.HarborChart
public import PCoeff.HarborTrace

/-! # An integral rectangle test on a near-comparison -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}


open PMix.Fixed.Clock Edge Traverse RankBand.Harbor
variable {a : ℝ} {p : Rows (Fin k)} {M : List (Arrow (Fin k))}


theorem trace_test (X : Spot C) (hf : Prism.Faithful C.row)
    (hi : PMix.Window.Independent X.w) (hu : Gently C u)
    (h : Above C.row X.w X.z f (1-u)) (ha : 0 < a)
    (hb : a ≤ |C.row.jump X.w ⬝ᵥ f| * (height C.row X.z ⬝ᵥ f)) :
    ∃ m : ℕ, (m:ℝ) * |C.row.jump X.w ⬝ᵥ f| ≤
      (toll C + Speed.length C.L) * u ∧
      Traced C.row X.w X.z |C.row.jump X.w ⬝ᵥ f| m := by
  obtain ⟨m,hm,he⟩ := X.head_matching hf hi hu h ha hb
  have hz := source_base C.cut C.standard X.rear
  exact ⟨m,hm,traced C.standard (slice_normal C.cut X.front).1 hi hz.1 hz.2 he⟩

end Spot
end Peak.Channeled
end PMix.Fixed
