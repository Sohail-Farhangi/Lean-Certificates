module

public import PCoeff.AbsoluteTable
public import PCoeff.GroupingMoment

/-! # Every sufficiently inclusive dictionary satisfies the drift criterion -/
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

open PMix.Fixed.Radial.Plant
variable {ι : Type} {δ : ℝ} {d : ℕ}


theorem wide (h : Axis p a b L R) (hne : L ≠ R) (hc : Clean (A++J))
    (hl : B.Lit J) (hk : 4 ≤ B.dim) :
    ∃ F : Finset (Gaps p A J), ∃ δ : ℝ, 0 < δ ∧ δ * B.dim ≤ 1 ∧
      (∀ i : Gaps p A J, Admissible δ (B.mat i)) ∧
      ∀ {a₀ p₀ : ℝ} {ι : Type} [Fintype ι] {d : ℕ} (M : Margin p A J a₀)
        (D : Free (gauge C M) p₀ ι), Return.offers C M D (table F d) →
          Wide (B.bundle D.item) δ := by
  obtain ⟨F,⟨i,hi⟩,hf⟩ := B.finite_tests C h hne hc
  obtain ⟨δ,hd,hu,ha⟩ := B.spread C h.1 hl hk
  let X (i : F) := B.mat i.val
  have hh : Carries B.mat F X := fun j hj ↦ ⟨⟨j,hj⟩,rfl⟩
  have hm (i : F) : Admissible δ (X i) := ha _
  obtain ⟨hs,hg⟩ := hf hh (fun i ↦ (hm i).unit)
  refine ⟨F,δ,hd,hu,ha,?_⟩
  intro a₀ p₀ ι _ d M D ho
  have ht := B.table_chunk C h.1 M D ho
  have hd' := D.pos.trans_eq ho.1
  have hv := B.bundle_growth C h.1 hl hk hd ha D.item
  have : NeZero B.dim := ⟨by omega⟩
  exact ⟨hk,hd,hu,hv.adm,Grouping.carry_sep hs hd' ht,
    ⟨B.dual,B.skew_dual h.1,B.unit_dual h.1,fun i ↦ B.dual_preserved h.1 (C.loop _)⟩,
    hv.grows,Grouping.carry_high hm (hg.high hm (by omega)) hd' ⟨i,hi⟩ ht⟩

end Frame

end Absolute

end PMix.Fixed
