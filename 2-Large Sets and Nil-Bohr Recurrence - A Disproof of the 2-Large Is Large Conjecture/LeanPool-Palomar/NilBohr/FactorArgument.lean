module

public import NilBohr.LinearVisits
public import NilBohr.Semiopen
public import NilBohr.ClopenCorrespondence
public import NilBohr.SimultaneousReturns
public import NilBohr.ThreeColors

/-! # From characteristic factors to arithmetic largeness -/

@[expose] public section
namespace NilBohr
open Set Function TopologicalSpace ProLimits NilSystems

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure FactorMap (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y) : Prop where
  cont : Continuous π
  onto : Surjective π
  intertwine : Semiconj π T R

theorem FactorMap.minimal {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y}
    (h : FactorMap T R π) (hm : ForwardMinimal T) : ForwardMinimal R := by
  intro y W ho hn
  obtain ⟨x, rfl⟩ := h.onto y
  obtain ⟨z, hz⟩ := hn
  obtain ⟨w, rfl⟩ := h.onto z
  obtain ⟨n, hn, hi⟩ := hm x _ (ho.preimage h.cont) ⟨w,hz⟩
  exact ⟨n, hn, by rw [← h.intertwine.iterate_right n x]; exact hi⟩

/-- The maximal factor among inverse limits of members of K. -/
structure MaximalProFactor (K : SystemClass) (T : X ≃ₜ X) (R : Y ≃ₜ Y)
    (π : X → Y) : Prop extends FactorMap T R π where
  pro : IsPro K Y R
  maximal : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
    (Q : Z ≃ₜ Z) (f : X → Z), FactorMap T Q f → IsPro K Z Q →
      ∃ g : Y → Z, FactorMap R Q g ∧ f = g ∘ π

/-- Existence and the qualitative linear characteristic property are kept
separate. Neither assumes the exceptional set bound of Theorem 4.3. -/
def HasMaximalFactors (K : SystemClass) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X), ForwardMinimal T →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (R : Y ≃ₜ Y) (π : X → Y), MaximalProFactor K T R π

def Characteristic (K : SystemClass) : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y), ForwardMinimal T →
    MaximalProFactor K T R π → LinearLifting T π

variable [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
  [Nonempty X] {K : SystemClass} {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y}

/-- Theorem 4.3 for every factor satisfying linear lifting. -/
theorem exceptional_returns (hm : ForwardMinimal T) (h : FactorMap T R π)
    (hl : LinearLifting T π) (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) := by
  let : Nonempty Y := ⟨π (Classical.ofNonempty : X)⟩
  exact exceptional_not_piecewise
    (multipleReturns_image_interior T R π h.cont h.onto h.intertwine hm U ho ℓ)
    (finite_shift_lift T R π h.intertwine hm (h.minimal hm) hl U ho ℓ)

/-- Theorem 4.3 from the qualitative characteristic-factor theorem. -/
theorem theorem43 (hc : Characteristic K) (hm : ForwardMinimal T)
    (h : MaximalProFactor K T R π) (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  exceptional_returns hm h.toFactorMap (hc _ _ T R π hm h) U ho ℓ

theorem PiecewiseSyndetic.positive {S : Set ℕ} (hS : PiecewiseSyndetic S) :
    PiecewiseSyndetic (S ∩ {n | 0 < n}) := by
  obtain ⟨B,C,⟨b,hb⟩,ht,rfl⟩ := hS
  refine ⟨B ∩ {n | 0 < n}, C, ⟨b, fun a ha => ?_⟩, ht, by ext; simp; tauto⟩
  obtain ⟨i, hi, hi'⟩ := hb a ha
  exact ⟨i, hi, hi', show 0 < a+i by omega⟩

/-- The two cases in the proof of Theorem 1.7(ii). -/
theorem two_cells {S : Set ℕ} (hS : PiecewiseSyndetic S) (hm : ForwardMinimal T)
    (h : FactorMap T R π) (hl : LinearLifting T π)
    (hret : ∀ V : Set Y, IsOpen V → V.Nonempty → ∀ ℓ : ℕ, 0 < ℓ →
      (S ∩ multipleReturns R V ℓ).Nonempty)
    (U : Fin 2 → Set X) (ho : ∀ i, IsClopen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ i, (S ∩ multipleReturns T (U i) ℓ).Nonempty := by
  by_cases hall : π '' U 0 = univ
  · refine ⟨0, ?_⟩
    by_contra hn
    apply exceptional_returns hm h hl (U 0) (ho 0).isOpen ℓ
    apply hS.positive.mono
    rintro d ⟨hd, hdpos⟩
    rw [hall, interior_univ]
    exact ⟨⟨hdpos, π (Classical.ofNonempty : X), fun _ _ => trivial⟩, fun h' => hn ⟨d,hd,h'⟩⟩
  · let V := (π '' U 0)ᶜ
    have hv : IsOpen V := ((ho 0).isClosed.isCompact.image h.cont).isClosed.isOpen_compl
    have hn : V.Nonempty := Set.nonempty_compl.mpr hall
    obtain ⟨d,hd,hpos,y,hy⟩ := hret V hv hn ℓ hℓ
    obtain ⟨x,rfl⟩ := h.onto y
    refine ⟨1, d, hd, hpos, x, fun j hj => ?_⟩
    obtain ⟨i, hi⟩ := hcov (T^[j*d] x)
    fin_cases i
    · exact False.elim (hy j hj ⟨_, hi, h.intertwine.iterate_right _ x⟩)
    · exact hi

/-- Theorem 1.7(ii) from three distinct structural inputs. -/
theorem twoLarge_of_piecewise (h41 : Theorem41 K) (hex : HasMaximalFactors K)
    (hc : Characteristic K) {S : Set ℕ} (hS : PiecewiseSyndetic S)
    (hrec : NilBohrRecurrent S) : TwoLarge S := by
  apply (twoLarge_iff_clopenRecurrence S).mpr
  intro X _ _ _ _ T hmin
  obtain ⟨Y, top, comp, metr, R, π, h⟩ := hex X T hmin
  let : Nonempty Y := ⟨π (Classical.ofNonempty : X)⟩
  exact two_cells hS hmin h.toFactorMap (hc X Y T R π hmin h)
    (pro_multiple_of_theorem41 h41 hrec Y R h.pro (h.toFactorMap.minimal hmin))

end NilBohr
