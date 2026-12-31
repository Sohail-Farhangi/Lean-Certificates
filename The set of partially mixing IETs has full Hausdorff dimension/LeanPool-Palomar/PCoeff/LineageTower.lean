module

public import PCoeff.LineageFirst
public import PMix.Stage
public import PMix.StageTiles
public import PMix.Refines
public import PMix.StageBound
public import PMix.Portion

/-! # Positive first-return towers in a general order -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.SectionMap Matrix Set
open scoped Matrix
namespace PMix.Lineage

variable {n : ℕ} {R₀ : Docket n} {δ σ : ℝ} {x h : Row (n+2)}

structure Stage (R₀ : Docket n) (x h : Row (n+2)) (σ : ℝ) where
  word : List (Arrow (Fin (n+2)))
  width : Row (n+2)
  path : Walk R₀.base word R₀.row
  cut : Widths word x width
  height : h = (1 : Row (n+2)) ᵥ* product ℝ word
  inside : Spread width σ

namespace Stage
variable (U : Stage R₀ x h σ)

theorem length (i : Fin (n+2)) : ((itinerary U.word i).length : ℝ) = h i := by
  exact (itinerary_real U.word i).trans (congrFun U.height.symm i)

theorem positive (i : Fin (n+2)) : 0 < U.width i := (U.path.width_iff.mp U.cut).1 i

theorem area (hx : Normalized x) : h ⬝ᵥ U.width = 1 := by
  refine (congrArg (fun v ↦ v ⬝ᵥ U.width) U.height).trans ?_
  rw [← Matrix.dotProduct_mulVec,← (U.path.width_iff.mp U.cut).2]
  simpa [dotProduct] using hx.2

theorem le_total (i : Fin (n+2)) : U.width i ≤ total U.width :=
  Finset.single_le_sum (fun j _ ↦ (U.positive j).le) (Finset.mem_univ _)

theorem area_le (hx : Normalized x) (hd : Direction δ h) :
    1 ≤ total h * total U.width := by
  rw [← U.area hx,show total h = ∑ i, h i from rfl,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (U.le_total i) (hd.nonneg i)

theorem le_area (hx : Normalized x) (hd : Direction δ h) :
    δ * total h * total U.width ≤ 1 := by
  rw [← U.area hx,show total U.width = ∑ i, U.width i from rfl,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd.spread i) (U.positive i).le

end Stage
end PMix.Lineage
end

section
open PMix.Wedge PMix.Rauzy MeasureTheory Set
namespace PMix.Lineage.Stage
variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ c : ℝ} (U : Stage R₀ x h σ)

def floorSet (i : Fin (n+2)) (k : ℕ) :=
  level R₀.base R₀.row x U.width i k

abbrev Floors := (i : Fin (n+2)) × Fin (itinerary U.word i).length

def cell (a : U.Floors) := U.floorSet a.1 a.2

theorem mass (hx : Normalized x) {i k} (hk : k < (itinerary U.word i).length) :
    μ.real (U.floorSet i k) = U.width i :=
  U.path.level_measure R₀.valid U.cut hx.2 hk

def tiles (hx : Normalized x) (S : Set ℝ)
    (hl : ∀ i k, k < (itinerary U.word i).length → c * U.width i ≤ μ.real (U.floorSet i k ∩ S)) :
    Tiles S c (total U.width) where
  I := U.Floors
  finite := inferInstance
  cell := U.cell
  cover := by
    intro t ht
    have ht' : t ∈ base x := by rwa [base,hx.2]
    obtain ⟨i,k,hk,hm⟩ := U.path.reach R₀.valid U.cut ht'
    exact mem_iUnion.mpr ⟨⟨i,k,hk⟩,hm⟩
  meas := by
    rintro ⟨i,k,hk⟩
    obtain ⟨a,ha⟩ := U.path.level_interval R₀.valid U.cut hk
    change MeasurableSet (level R₀.base R₀.row x U.width i k)
    rw [ha]
    exact measurableSet_Ico
  disj := by
    rintro ⟨i,k,hk⟩ ⟨j,m,hm⟩ hn
    refine U.path.level_disjoint R₀.valid U.cut hk hm ?_
    rintro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hn rfl
  diam := by
    rintro ⟨i,k,hk⟩ u hu v hv
    obtain ⟨a,ha⟩ := U.path.level_interval R₀.valid U.cut hk
    have hh : u ∈ Ico a (a+U.width i) := by rw [← ha]; exact hu
    have hh' : v ∈ Ico a (a+U.width i) := by rw [← ha]; exact hv
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [hh.1,hh.2,hh'.1,hh'.2,U.le_total i]
  lower := fun a ↦ by
    change c * μ.real (U.floorSet a.1 a.2) ≤ _
    rw [U.mass hx a.2.isLt]
    exact hl _ _ a.2.isLt

end PMix.Lineage.Stage
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree Matrix Set
open scoped Matrix
namespace PMix.Lineage.Stage

variable {n : ℕ} {R₀ : Docket n} {h g x : Row (n+2)} {σ : ℝ} (U : Stage R₀ x h σ) (V : Stage R₀ x g σ)

def Refines : Prop :=
  ∃ v, V.word = U.word ++ v ∧ Walk R₀.row v R₀.row ∧
    ∀ i j, 0 < product ℝ v i j

theorem has_piece (hf : U.Refines V) (i j : Fin (n+2))
    (k : ℕ) (hk : k < (itinerary U.word i).length) :
    ∃ m < (itinerary V.word j).length, V.floorSet j m ⊆ U.floorSet i k := by
  obtain ⟨v,hw,hv,hpos⟩ := hf
  have hm : Widths v U.width V.width := by
    apply hv.width_iff.mpr
    refine ⟨V.positive,?_⟩
    apply Matrix.mulVec_injective_of_isUnit (U.path.product_isUnit ℝ)
    rw [← (U.path.width_iff.mp U.cut).2,mulVec_mulVec,← product_append,← hw]
    exact (V.path.width_iff.mp V.cut).2
  rw [hw]
  exact U.path.subfloor R₀.valid U.cut hv hm (hpos i j) hk

end PMix.Lineage.Stage
end

section
open PMix.Wedge PMix.Window PMix.Rauzy Matrix Set
open scoped Matrix
namespace PMix.Lineage.Stage

variable {n : ℕ} {R₀ : Docket n} {δ σ C : ℝ} {x h g : Row (n+2)} {U : Stage R₀ x h σ} {V : Stage R₀ x g σ}

theorem mass_column (U : Stage R₀ x h σ) (hx : Normalized x) (hd : Direction δ h)
    (hs : 0 < σ) (i : Fin (n+2)) : σ ≤ total h * U.width i := by
  apply le_trans (le_mul_of_one_le_right hs.le (U.area_le hx hd))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (U.inside i) hd.pos.le

theorem fits (U : Stage R₀ x h σ) (V : Stage R₀ x g σ) (hx : Normalized x)
    (hd : Direction δ h) (hd' : Direction δ g) (hs : 0 < σ)
    (hl : total h ≤ σ * (δ * total g)) :
    base V.width ⊆ piece R₀.row.top U.width R₀.first := by
  rw [R₀.first_piece]
  apply Ico_subset_Ico le_rfl
  change total V.width ≤ U.width R₀.first
  apply le_of_mul_le_mul_left _ hd.pos
  apply le_trans _ (U.mass_column hx hd hs R₀.first)
  apply (mul_le_mul_of_nonneg_right hl
    ((V.positive R₀.first).le.trans (V.le_total R₀.first))).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right hs.le (V.le_area hx hd')

theorem mass_pair (V : Stage R₀ x g σ) (hx : Normalized x) (hd : Direction δ h)
    (hd' : Direction δ g) (hδ : 0 < δ) (hs : 0 < σ)
    (hC : 0 < C) (hu : total g ≤ C * total h) (i j : Fin (n+2)) :
    δ * σ / C ≤ h i * V.width j := by
  rw [div_le_iff₀ hC]
  have hf := mul_le_mul_of_nonneg_left (V.mass_column hx hd' hs j) hδ.le
  apply hf.trans
  have hv := mul_le_mul_of_nonneg_right hu (V.positive j).le
  apply (mul_le_mul_of_nonneg_left hv hδ.le).trans
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hd.spread i) (V.positive j).le) hC.le]

end PMix.Lineage.Stage
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree Matrix Set MeasureTheory
open scoped Matrix
namespace PMix.Lineage.Stage

variable {n : ℕ} {R₀ : Docket n} {h g y x : Row (n+2)} {δ σ C : ℝ}
  (U : Stage R₀ x h σ) (V : Stage R₀ x g σ) (W : Stage R₀ x y σ)

theorem inside_size (hx : Normalized x) (hd : Direction δ h)
    (hw : Direction δ y) (hδ : 0 < δ) (hs : 0 < σ) (hC : 0 < C)
    (hup : total y ≤ C * total h) (i j : Fin (n+2)) :
    δ * σ / C * U.width i ≤ W.width j := by
  have hm := W.mass_pair hx hd hw hδ hs hC hup i j
  have he : h i * U.width i ≤ 1 := by
    apply le_trans _ (U.area hx).le
    exact Finset.single_le_sum (f := fun a ↦ h a * U.width a)
      (fun a _ ↦ mul_nonneg (hd.nonneg a) (U.positive a).le) (Finset.mem_univ _)
  apply (mul_le_mul_of_nonneg_right hm (U.positive i).le).trans
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (W.positive j).le he

theorem in_near (hs : base W.width ⊆ piece R₀.row.top V.width R₀.first)
    (j : Fin (n+2)) {m : ℕ} (hm : m < (itinerary V.word R₀.first).length) :
    W.floorSet j m ⊆ V.floorSet R₀.first m ∩
      nearSet (exchange R₀.π (R₀.strip x)) (itinerary W.word j).length (total V.width) := by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨ht₁,_,he,ht₂,_⟩ := (W.path.tower R₀.valid W.cut ht).1
  refine ⟨⟨_,hs ht₁,rfl⟩,?_⟩
  change dist ((exchange R₀.π (R₀.strip x))^[(itinerary W.word j).length]
    ((R₀.base.iet x)^[m] t)) ((R₀.base.iet x)^[m] t) ≤ total V.width
  rw [← R₀.label,← Function.iterate_add_apply,add_comm _ m,
    Function.iterate_add_apply,he,Real.dist_eq,
    V.path.shift R₀.valid V.cut (hs ht₁) (hs ht₂) hm.le,abs_le]
  have ha := hs ht₁
  have hb := hs ht₂
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,V.le_total R₀.first]

end PMix.Lineage.Stage
end
