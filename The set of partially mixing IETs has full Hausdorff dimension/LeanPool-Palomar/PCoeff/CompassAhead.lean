module

public import PCoeff.BridgeWords

/-! # Orienting every real coordinate by the positive displacement monoid -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}


def Ahead (p : Rows (Fin k)) (x : Fin k → ℝ) (t : ℝ) :=
  ∃ U : List (Fin k), U ≠ [] ∧ p.jump x ⬝ᵥ vector U = t

theorem one (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) :
    Ahead p x (p.jump x i) :=
  ⟨[i],List.cons_ne_nil _ _,by rw [Traverse.Region.vector_one,dotProduct_single,mul_one]⟩

theorem Ahead.add (hu : Ahead p x a) (hv : Ahead p x b) : Ahead p x (a+b) := by
  obtain ⟨U,hU,rfl⟩ := hu
  obtain ⟨V,_,rfl⟩ := hv
  exact ⟨U++V,by simp [hU],by rw [append_vector,dotProduct_add]⟩

theorem no_null (hp : p.Valid) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < Suspend.height p z i) : ¬ Ahead p x 0 := by
  rintro ⟨U,hU,he⟩
  have hh : Suspend.height p (vector U) = 0 := by
    have hy := Defect.Riding.read_jump hp hi (U:=[]) (V:=U)
      (by change 0 = _; linarith only [he])
    rw [← hy]
    ext; simp [vector]
  exact hU (Edge.cost_zero hz (orthogonal hp hh z))

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
