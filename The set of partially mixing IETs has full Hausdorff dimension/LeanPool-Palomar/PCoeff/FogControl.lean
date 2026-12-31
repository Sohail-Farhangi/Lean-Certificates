module

public import PCoeff.FogPrice
public import PCoeff.FogMist

/-! # Flag scarcity forces the suspension into the finite volume cover -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}


variable {T : ℝ}

theorem Scarce.mem (h : Scarce p z d) (hk : 1 ≤ k)
    (hz : z ∈ cone p) (hb : ∀ i, height p z i ≤ T) :
    z ∈ mist p T d := by
  have ht i : |position p.top z i| = Suspend.up p z i := abs_of_nonneg (hz.1 i)
  have hv i : |position p.bottom z i| = dn p z i :=
    abs_of_nonpos (neg_nonneg.mp (hz.2 i))
  obtain ⟨i,hi⟩ := focus (z:=z) (d:=d) (T:=T) hk p.top
    (fun i ↦ (ht i).le.trans ((up_le hz i).trans (hb i))) (by
      intro i j hij
      rw [ht,ht]
      exact (le_add_of_nonneg_right (le_min (hz.2 i) (hz.2 j))).trans (h i j hij))
  obtain ⟨j,hj⟩ := focus (z:=z) (d:=d) (T:=T) hk p.bottom
    (fun i ↦ (hv i).le.trans ((dn_le hz i).trans (hb i))) (by
      intro i j hij
      rw [hv,hv]
      exact (le_add_of_nonneg_left (le_min (hz.1 i) (hz.1 j))).trans (h i j hij))
  exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
