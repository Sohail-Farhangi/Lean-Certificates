module

public import PCoeff.MarkerSuffix
public import PCoeff.Prior

/-! # The next marker excludes every earlier start of the same delimiter -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}


theorem no_early (C : Return.Cut r A J) (hc : Clean (A++J))
    (ht : Walk r t r) (hs : A ++ marked A J g.val = t ++ (A++J) ++ b)
    (hl : t.length < (Rauzy.segment A J g.val).length) :
    t = [] := by
  by_contra hn
  have he : (A++J) ++ (g.val++A++J) = t ++ (A++J) ++ b := by
    simpa only [marked,Rauzy.segment,List.append_assoc] using hs
  obtain ⟨u,h₁,h₂⟩ := clean_overlap hc he hn
  rw [h₁] at ht hl
  have hw := (C.left.append C.right).after ht
  have eq : marked A J g.val = marked A J u ++ b := by
    rw [show marked A J g.val = J ++ (g.val++A++J) by simp [marked,Rauzy.segment],h₂]
    simp only [marked,Rauzy.segment,List.append_assoc]
  have hh := g.property.2 u hw b eq
  simp only [Rauzy.segment,List.length_append] at hl
  omega

end Dock
end PMix.Fixed
