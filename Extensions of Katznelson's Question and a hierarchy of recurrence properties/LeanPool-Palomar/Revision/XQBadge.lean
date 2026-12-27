module
public import Revision.XQChop

/-! Exact leading-term labels and their multiset order for PET induction. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

abbrev Badge := ℕ × ℤ

def label (p : Pol) : Badge := (p.natDegree,p.leadingCoeff)
def weightOf (M : Multiset Badge) := M.map Prod.fst

def Covers (M : Multiset Badge) (F : Finset Pol) := ∀ p ∈ F, label p ∈ M

theorem badge_list (F : Finset Pol) : Covers (F.val.map label) F :=
  fun p hp => Multiset.mem_map.mpr ⟨p,hp,rfl⟩

theorem drop_label (v : Badge) (N : Multiset Badge) :
    Multiset.IsDershowitzMannaLT (weightOf N) (weightOf (v ::ₘ N)) := by
  refine ⟨weightOf N,0,{v.1},by simp,by simp,by simp [weightOf,add_comm],?_⟩
  simp

def transport (b : Pol) (u : Badge) :=
  if u.1 = b.natDegree then (u.1,u.2-b.leadingCoeff) else u

theorem transport_first (b : Pol) (u : Badge) : (transport b u).1 = u.1 := by
  unfold transport; split <;> rfl

theorem pay (b : Pol) (N : Multiset Badge) (Q : Finset Pol)
    (h : ∀ p ∈ Q, p.natDegree < b.natDegree) :
    Multiset.IsDershowitzMannaLT
      (weightOf (N.map (transport b) + Q.val.map label)) (weightOf (label b ::ₘ N)) := by
  refine ⟨weightOf N,weightOf (Q.val.map label),{b.natDegree},by simp,?_,?_,?_⟩
  · simp [weightOf, Multiset.map_map,transport_first]
  · simp [weightOf,label,add_comm]
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hu
  exact ⟨_,Multiset.mem_singleton_self _,h r hr⟩


end Katznelson.Progression
end
