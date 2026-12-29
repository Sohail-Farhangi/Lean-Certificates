module
public import Covers.Boxes

/-! An inversion at both endpoints of each interpolated sector suffices, even in case of ties. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

abbrev Level := Index → ℤ

def side : Index → Bool :=
  ![true,true,false,false,false,false,true,true,true,true,true]

def separates (a b l : Level) (s : Bool) (i j : Index) :=
  if side j = s then l i < l j else a j < a i ∧ b j < b i

instance sepDec (a b l : Level) (s : Bool) (i j : Index) :
    Decidable (separates a b l s i j) := by
  unfold separates; infer_instance

def Tests (a b l : Level) (s : Bool) (k : Code) (J : Index → Code) :=
  hold (fun i => side i = s) (boxes k) ∧
  ∀ i, side i = s → hold (separates a b l s i) (boxes (J i))

instance testDec (a b l : Level) (s : Bool) (k : Code) (J : Index → Code) :
    Decidable (Tests a b l s k J) := by
  unfold Tests; infer_instance

def Crosses (a b : Level) (s : Bool) : Prop :=
  ∀ y, UnitVec y → ∃ i j, side i = s ∧ side j ≠ s ∧ 0 < atV (row i) y ∧
    0 < atV (row j) y ∧ a j < a i ∧ b j < b i

theorem crosses {a b l : Level} {s : Bool} {k : Code} {J : Index → Code}
    (h : Tests a b l s k J) : Crosses a b s := by
  classical
  intro y hy
  let F := Finset.univ.filter fun i => side i = s ∧ 0 < atV (row i) y
  obtain ⟨u,hu⟩ := hits hy k h.1
  have hF : F.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  obtain ⟨i,hi,hm⟩ := F.exists_max_image l hF
  obtain ⟨_,hi',ht⟩ := Finset.mem_filter.mp hi
  obtain ⟨j,hj,ht'⟩ := hits hy (J i) (h.2 i hi')
  unfold separates at hj
  split at hj
  · rename_i e
    exact ((hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,ht'⟩)).not_gt hj).elim
  · rename_i e
    exact ⟨i,j,hi',e,ht,ht',hj⟩

def Bi (a b : Level) := Crosses a b true ∧ Crosses a b false

end Katznelson.Eleven.Charts
end
