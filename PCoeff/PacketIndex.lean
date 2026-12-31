module

public import PCoeff.PacketReading
public import PCoeff.PacketSeparate
public import PCoeff.PacketRate

/-! # Representative ordinary histories with controlled overlap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}

open PMix.Window.Gate Real
variable {H : ℤ → Box S} {β : ℝ}

open PMix.Tree Deck Pressure
variable {ι η : Type} [Fintype ι] [Fintype η] {ρ : ℝ}
   (P : Pack (gauge S.cut S.margin) K ρ n ι η) {w : List (ι ⊕ η)}


structure Representatives (W : Wings S K L T n) (C : ℝ) (j : ℕ) where
  Idx : Type
  [finite : Fintype Idx]
  box : Idx → Set (Space (p+2))
  path : Idx → ℤ → Box S
  opens : ∀ i, IsOpen (box i)
  good : ∀ i, W.Joined (path i)
  bound : (Fintype.card Idx:ℝ) ≤ exp (C*n*j)
  overlap : ∀ μ : Measure (Space (p+2)), IsFiniteMeasure μ → μ.real univ ≤ 1 →
    ∑ i, μ.real (box i) ≤ 2^j
  represents : ∀ H, W.Joined H → ∀ t : ℝ, 0 < t →
    ∃ i, t • point S.cut S.standard H 1 false ∈ box i ∧ clip H 1 j = clip (path i) 1 j

attribute [instance] Representatives.finite

def listIndex (j : ℕ) :=
  (Finset.univ.image (List.ofFn : Word (ι ⊕ η) j → List (ι ⊕ η))).filter fun w ↦
    ∃ H, W.Joined H ∧ clip H 1 j = w.map P.item

theorem index_iff : w ∈ listIndex W P j ↔ w.length = j ∧
    ∃ H, W.Joined H ∧ clip H 1 j = w.map P.item := by
  rw [listIndex,Finset.mem_filter]
  apply and_congr_left'
  constructor
  · intro hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  intro hw
  subst j
  exact Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,List.ofFn_get w⟩

theorem index_bound (hK : 0 < K) (j : ℕ) :
    (Fintype.card (listIndex W P j):ℝ) ≤ exp (Pack.entropy (gauge S.cut S.margin) K*n*j) := by
  have ha : (listIndex W P j).card ≤ Fintype.card (Word (ι ⊕ η) j) :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (Finset.card_univ.le))
  rw [Fintype.card_coe]
  refine (Nat.cast_le.mpr ha).trans ?_
  change (Fintype.card (Fin j → ι ⊕ η):ℝ) ≤ _
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm _ (j:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (P.alphabet_bound hK) _

end Bridge

end Mosaic

end PMix.Fixed
