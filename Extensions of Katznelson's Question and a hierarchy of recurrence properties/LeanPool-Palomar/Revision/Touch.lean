module
public import Katznelson.AbelianHits

/-! The Hausdorff kernel of a semitopological group. See Moors and Namioka, §1. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology
open Function


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Touch (x y : X) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → x ∈ U → y ∈ V → (U ∩ V).Nonempty

theorem Touch.map {x y : X} (h : Touch x y) {f : X → Y} (hf : Continuous f) :
    Touch (f x) (f y) := by
  intro U V hu hv hx hy
  obtain ⟨t,ha,hb⟩ := h _ _ (hu.preimage hf) (hv.preimage hf) hx hy
  exact ⟨f t,ha,hb⟩

theorem Touch.refl (x : X) : Touch x x := fun _ _ _ _ h k => ⟨x,h,k⟩

variable {G : Type} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

theorem Touch.trans {x y z : G} (h : Touch x y) (k : Touch y z) : Touch x z := by
  intro U V hu hv hx hz
  let g := y * x⁻¹
  have hg : g*x = y := inv_mul_cancel_right _ _
  have hc : Continuous fun t => g⁻¹*t := continuous_const_mul _
  obtain ⟨w,hw,hv'⟩ := k _ _ (hu.preimage hc) hv (by change g⁻¹*y ∈ U; rw [← hg,inv_mul_cancel_left]; exact hx) hz
  have h' : Touch (g⁻¹*w) w := by
    have e := h.map (continuous_mul_const (y⁻¹*w))
    simpa [g,mul_assoc] using e
  exact h' _ _ hu hv hw hv'

theorem Touch.symm {x y : X} (h : Touch x y) : Touch y x := by
  intro U V hu hv hx hy
  rw [Set.inter_comm]
  exact h _ _ hv hu hy hx

def kernel (G : Type) [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] : Subgroup G where
  carrier := {x | Touch 1 x}
  one_mem' := Touch.refl _
  mul_mem' {x y} hx hy := by
    have h : Touch 1 x := hx
    have k := (show Touch 1 y from hy).map (continuous_const_mul x)
    exact h.trans (by simpa using k)
  inv_mem' {x} hx := by
    have h := (show Touch 1 x from hx).symm.map
      (continuous_const_mul x⁻¹)
    change Touch 1 x⁻¹
    simpa only [Function.comp_apply,id_eq,inv_mul_cancel,mul_one] using h

instance : (kernel G).Normal := by
  constructor
  intro x hx g
  have h := (show Touch 1 x from hx).map
    ((continuous_const_mul g).mul_const g⁻¹)
  change Touch 1 (g*x*g⁻¹)
  simpa using h

theorem eq_iff_touch (x y : G) :
    (x : G ⧸ kernel G) = (y : G ⧸ kernel G) ↔ Touch x y := by
  rw [QuotientGroup.eq]
  change Touch 1 (x⁻¹*y) ↔ Touch x y
  constructor
  · intro h
    simpa using h.map (continuous_const_mul x)
  intro h
  simpa using h.map (continuous_const_mul x⁻¹)

end Katznelson.Hull
end
