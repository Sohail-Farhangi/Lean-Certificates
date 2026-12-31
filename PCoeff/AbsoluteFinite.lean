module

public import PCoeff.AbsoluteBoost
public import PMix.BoostPower

/-! # A finite subalphabet forces both algebraic hypotheses -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order
variable {a b : Fin k} {L R : List (Fin k)}

open PMix.Fixed.Return PMix.Marker
variable {A J : List (Arrow (Fin k))} (C : Cut p A J)


include C
theorem finite_tests (h : Axis p a b L R) (hne : L ≠ R) (hc : Clean (A++J)) :
    ∃ F : Finset (Gaps p A J), F.Nonempty ∧
      ∀ {η : Type} {D : η → Square B.dim}, Carries B.mat F D →
        (∀ i, IsUnit (D i)) → Separating D ∧ Boosts D := by
  obtain ⟨F,hf⟩ := (B.offers C h hc).finite
  obtain ⟨G,hg⟩ := (B.expansion C h hne hc).finite
  classical
  let i : Gaps p A J := ⟨[],.nil _,fun w _ _ _ ↦ Nat.zero_le w.length⟩
  refine ⟨insert i (F ∪ G),Finset.insert_nonempty _ _,?_⟩
  intro η D hd hu
  have hh := hd.mono (Finset.subset_insert _ _)
  exact ⟨(hf (hh.mono Finset.subset_union_left)).separating (B.invert h.1 C.right) hu h,
    hg (hh.mono Finset.subset_union_right)⟩

end Frame

end Absolute

end PMix.Fixed
