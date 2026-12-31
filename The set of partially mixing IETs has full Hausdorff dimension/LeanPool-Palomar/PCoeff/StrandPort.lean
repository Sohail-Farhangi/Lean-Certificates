module

public import PCoeff.StrandRear
public import PCoeff.TwinEntrance

/-! # Identifying an internal cut as a section for the return-volume identity -/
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

open Return
variable {E J : List (Arrow (Fin k))} {H : Block p E J 1}


theorem port (D : Cut p E J) (h : Walk p l q) (hv : l <+: spell H) (hn : l ≠ spell H) :
    ∃ d : Dock.Port p E J q, d.start = l ∧ d.block = H := by
  obtain ⟨t,ht⟩ := hv
  have hw := D.loop H
  rw [← ht] at hw
  obtain ⟨r,hr,hq⟩ := reverse_split hw
  rw [(hr.unique h rfl).2] at hq
  have hg : l ++ t = Rauzy.segment E J (H 0).val := ht.trans (spell_one H)
  have hne : t ≠ [] := fun he ↦ hn (by rw [← ht,he,List.append_nil])
  refine ⟨⟨l,t,H 0,h,hq,hg,hne⟩,rfl,?_⟩
  funext i
  rw [Subsingleton.elim i 0]; rfl

end Strand

end Hinge

end Prism
end PMix.Fixed
