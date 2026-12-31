module

public import PMix.Stage
public import PMix.Tiles

/-! # Fine finite partitions indexed by genuine return floors -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Rauzy MeasureTheory Set
namespace PMix.Reversal.Stage
variable {n : ℕ} {h x : Row (n+2)} {σ c : ℝ} (U : Stage x h σ)

def floorSet (i : Fin (n+2)) (k : ℕ) :=
  level (evenRows n) (reversal (n+1)) x U.width i k

abbrev Floors := (i : Fin (n+2)) × Fin (itinerary U.word i).length

def cell (a : U.Floors) := U.floorSet a.1 a.2

theorem mass (hx : Normalized x) {i k} (hk : k < (itinerary U.word i).length) :
    μ.real (U.floorSet i k) = U.width i :=
  U.path.level_measure (even_valid _) U.cut hx.2 hk

def tiles (hx : Normalized x) (S : Set ℝ)
    (hl : ∀ i k, k < (itinerary U.word i).length → c * U.width i ≤ μ.real (U.floorSet i k ∩ S)) :
    Tiles S c (total U.width) where
  I := U.Floors
  finite := inferInstance
  cell := U.cell
  cover := by
    intro t ht
    have ht' : t ∈ base x := by rwa [base,hx.2]
    obtain ⟨i,k,hk,hm⟩ := U.path.reach (even_valid _) U.cut ht'
    exact mem_iUnion.mpr ⟨⟨i,k,hk⟩,hm⟩
  meas := by
    rintro ⟨i,k,hk⟩
    obtain ⟨a,ha⟩ := U.path.level_interval (even_valid _) U.cut hk
    change MeasurableSet (level (evenRows n) (reversal (n+1)) x U.width i k)
    rw [ha]
    exact measurableSet_Ico
  disj := by
    rintro ⟨i,k,hk⟩ ⟨j,m,hm⟩ hn
    refine U.path.level_disjoint (even_valid _) U.cut hk hm ?_
    rintro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hn rfl
  diam := by
    rintro ⟨i,k,hk⟩ u hu v hv
    obtain ⟨a,ha⟩ := U.path.level_interval (even_valid _) U.cut hk
    have hh : u ∈ Ico a (a+U.width i) := by rw [← ha]; exact hu
    have hh' : v ∈ Ico a (a+U.width i) := by rw [← ha]; exact hv
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [hh.1,hh.2,hh'.1,hh'.2,U.le_total i]
  lower := fun a ↦ by
    change c * μ.real (U.floorSet a.1 a.2) ≤ _
    rw [U.mass hx a.2.isLt]
    exact hl _ _ a.2.isLt

end PMix.Reversal.Stage
