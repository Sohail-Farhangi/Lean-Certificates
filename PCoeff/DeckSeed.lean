module

public import PCoeff.DeckFixed
public import PCoeff.AbsoluteWide

/-! # The short packet supplies all algebraic tests in every enlargement -/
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

open PMix.Fixed.Order PMix.Fixed.Return PMix.Marker
variable {a b : Fin k} {L R : List (Fin k)} {A J : List (Arrow (Fin k))} (C : Cut p A J)

open PMix.Fixed.Radial.Plant PMix.Fixed.Deck PMix.Tree
variable {ι η : Type} {δ : ℝ} {n : ℕ}

include C in
theorem seed (h : Axis p a b L R) (hne : L ≠ R) (hc : Clean (A++J))
    (hl : B.Lit J) (hk : 4 ≤ B.dim) :
    ∃ (ι : Type) (_ : Fintype ι) (F : Packet (Gaps p A J) ι 1) (δ : ℝ),
      ∀ {η : Type} (f : η → Bundle (Gaps p A J)),
        (∀ i, ∃ j, f j = F.item i) → Wide (B.bundle f) δ := by
  obtain ⟨E,⟨i,hi⟩,hf⟩ := B.finite_tests C h hne hc
  obtain ⟨δ,hd,hu,ha⟩ := B.spread C h.1 hl hk
  let F := Packet.small (⟨i,hi⟩ : E) Subtype.val Subtype.val_injective
  refine ⟨E,inferInstance,F,δ,?_⟩
  intro η f he
  have hv := B.bundle_growth C h.1 hl hk hd ha f
  have hg : Carries B.mat E (B.bundle f) := by
    intro z hz
    obtain ⟨j,hj⟩ := he ⟨z,hz⟩
    refine ⟨j,?_⟩
    rw [B.bundle_eq C h.1,hj]
    simp [F,Packet.small,Packet.item,List.ofFn_succ,multiply]
  obtain ⟨hs,hh⟩ := hf hg (fun j ↦ (hv.adm j).unit)
  have : NeZero B.dim := ⟨by omega⟩
  exact ⟨hk,hd,hu,hv.adm,hs,⟨B.dual,B.skew_dual h.1,B.unit_dual h.1,
    fun j ↦ B.dual_preserved h.1 (C.loop _)⟩,hv.grows,hh.high hv.adm (by omega)⟩

end Frame

end Absolute

end PMix.Fixed
