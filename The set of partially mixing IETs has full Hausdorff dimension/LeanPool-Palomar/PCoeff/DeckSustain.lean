module

public import PCoeff.DeckPack
public import PCoeff.DeckStock
public import PCoeff.DeckSeed

/-! # Uniformly priced dictionaries at every prescribed drift -/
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

theorem sustain {a₀ : ℝ} (M : Margin p A J a₀)
    (h : Axis p a b L R) (hne : L ≠ R) (hc : Clean (A++J))
    (hl : B.Lit J) (hk : 4 ≤ B.dim) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ T : ℝ, ∀ N, ∃ n ≥ N,
      ∃ (ι η : Type) (_ : Fintype ι) (_ : Fintype η) (D : Pack (gauge C M) K ρ n ι η)
        (δ : ℝ), Wide (B.bundle D.item) δ ∧ Boost.Fast (B.bundle D.item) δ (8*T) D.law := by
  have : NeZero B.dim := ⟨by omega⟩
  obtain ⟨ι,f,F,δ,he⟩ := B.seed C h hne hc hl hk
  obtain ⟨U,hu,hu'⟩ := F.fixed (gauge C M)
  obtain ⟨V,hv⟩ := B.fast_stock C M h hne hc hl hk
  have hw := he F.item (fun i ↦ ⟨i,rfl⟩)
  have hj (i) : Preserves B.dual (B.bundle F.item i) := B.dual_preserved h.1 (C.loop _)
  obtain ⟨ρ,hp,hq,hs⟩ := Boost.driver F.law hw (B.skew_dual h.1) (B.unit_dual h.1) hj
  refine ⟨max U V,ρ,hu.trans_le (le_max_left _ _),hp,hq,fun T N ↦ ?_⟩
  obtain ⟨t,ht⟩ := hs (8*T)
  obtain ⟨n,hn,η,g,H,hh,hm⟩ := hv t N
  let D : Pack (gauge C M) (max U V) ρ n ι η :=
    ⟨F,H,hp,hq,hu'.mono (le_max_left _ _),hh.mono (le_max_right _ _)⟩
  refine ⟨n,hn,ι,η,f,g,D,δ,he D.item (fun i ↦ ⟨.inl i,rfl⟩),?_⟩
  have hd : B.bundle D.item = Sum.elim (B.bundle F.item) (B.bundle H.item) := by
    funext i
    cases i <;> rfl
  rw [hd]
  exact ht H.law (B.bundle H.item) (fun _ ↦ B.dual_preserved h.1 (C.loop _)) hm

end Frame

end Absolute

end PMix.Fixed
