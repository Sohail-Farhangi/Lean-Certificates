module
public import Revision.UNMat

/-! Recovering a determining window from subgroup rigidity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {A : Register} {K : Type} [Group K] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (P : Pack A K)

def localRules (F : Set A.Row) : Subgroup (Array A K) where
  carrier := {x | ∀ a, Projected F (shift A a x) P.H}
  one_mem' := fun _ => ⟨1,P.H.one_mem,fun _ _ => rfl⟩
  mul_mem' := by
    intro x y hx hy a
    obtain ⟨u,hu,hh⟩ := hx a
    obtain ⟨v,hv,hv'⟩ := hy a
    exact ⟨u*v,P.H.mul_mem hu hv,fun j hj => congrArg₂ (· * ·) (hh j hj) (hv' j hj)⟩
  inv_mem' := by
    intro x hx a
    obtain ⟨u,hu,hh⟩ := hx a
    exact ⟨_,P.H.inv_mem hu,fun j hj => congrArg Inv.inv (hh j hj)⟩

omit [T2Space K] in
theorem window_of_open {W : Set (Array A K)} (ho : IsOpen W)
    (hw : (P.H : Set (Array A K)) ⊆ W) :
    ∃ F : Set A.Row, F.Finite ∧ ∀ x, Projected F x P.H → x ∈ W := by
  classical
  have h (y : P.H) := same_box (ho.mem_nhds (hw y.property))
  choose F V hf hv he using h
  obtain ⟨S,hS⟩ := P.closed.isCompact.elim_finite_subcover
    (fun y => interior (V y)) (fun _ => isOpen_interior)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,mem_interior_iff_mem_nhds.mpr (hv ⟨y,hy⟩)⟩)
  refine ⟨⋃ y ∈ S, F y,S.finite_toSet.biUnion (fun y _ => hf y),?_⟩
  rintro x ⟨z,hz,h'⟩
  obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp (hS hz)
  exact he y z (interior_subset hy') x (fun i hi =>
    h' i (Set.mem_iUnion₂.mpr ⟨y,hy,hi⟩))

def Determines (F : Set A.Row) := ∀ x, (∀ a, Projected F (shift A a x) P.H) → x ∈ P.H

theorem determining (h : NormalNSS K) : ∃ F : Set A.Row, F.Finite ∧ Determines P F := by
  obtain ⟨W,ho,hw,he⟩ := rigid h P.closed P.diag P.steady
  obtain ⟨F,hf,hu⟩ := window_of_open P ho hw
  have hd : Diagonal (localRules P F) :=
    fun k _ => ⟨_,P.diag k,fun _ _ => rfl⟩
  have hs : Steady A (localRules P F : Set (Array A K)) := by
    intro a x hx b
    rw [PET.shifts]
    exact hx _
  refine ⟨F,hf,fun x hx => he _ hd hs ?_ hx⟩
  exact fun y hy => hu y (by simpa only [PET.shift_nil] using hy 0)

section
omit [CompactSpace K] [T2Space K]

def Conjugates (x : Array A K) := ∀ z ∈ P.H, x*z*x⁻¹ ∈ P.H

def Coherent (x : Array A K) := ∀ a, shift A a x * x⁻¹ ∈ P.H

theorem cprod {x y : Array A K} (hx : Conjugates P x) (hy : Conjugates P y) :
    Conjugates P (x*y) := by
  intro z hz
  simpa only [mul_inv_rev,mul_assoc] using hx _ (hy _ hz)

def L : Subgroup (Array A K) where
  carrier := {x | Conjugates P x ∧ Conjugates P x⁻¹ ∧ Coherent P x}
  one_mem' := by
    have h : Conjugates P 1 := fun z hz => by simpa using hz
    exact ⟨h,by simpa using h,fun _ => by
      change (1 : Array A K) * 1⁻¹ ∈ P.H; simp⟩
  mul_mem' := by
    rintro x y ⟨hx,hx',ha⟩ ⟨hy,hy',hb⟩
    refine ⟨cprod _ hx hy,by rw [mul_inv_rev]; exact cprod _ hy' hx',fun a => ?_⟩
    change shift A a x * shift A a y * (x*y)⁻¹ ∈ P.H
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using
      P.H.mul_mem (ha a) (hx _ (hb a))
  inv_mem' := by
    rintro x ⟨hx,hx',ha⟩
    refine ⟨hx',by rw [inv_inv]; exact hx,fun a => ?_⟩
    change (shift A a x)⁻¹ * (x⁻¹)⁻¹ ∈ P.H
    simpa only [inv_inv,mul_inv_rev,mul_assoc,inv_mul_cancel_left] using
      hx' _ (P.H.inv_mem (ha a))

theorem H_le : P.H ≤ L P := by
  intro x hx
  have h (z : Array A K) (hz : z ∈ P.H) : Conjugates P z :=
    fun _ hw => P.H.mul_mem (P.H.mul_mem hz hw) (P.H.inv_mem hz)
  exact ⟨h _ hx,h _ (P.H.inv_mem hx),
    fun a => P.H.mul_mem (P.steady a _ hx) (P.H.inv_mem hx)⟩

end

end Stability

end RegisterAction

end Katznelson.Lifting
end
