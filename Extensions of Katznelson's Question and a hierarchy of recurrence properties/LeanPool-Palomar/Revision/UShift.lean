module
public import Revision.UTransfer

/-! Changing the basepoint of an entire successful configuration gives invariance under lattice shifts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Cocycle
variable {K : Type} [TopologicalSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)

variable [IsTopologicalGroup K]

omit [IsTopologicalGroup K] in
theorem shift_sample (v : A.Row) (t : ℤ) (z : Z.Y) :
    normalize A (shift A v (α.sample A t z)) = α.sample A t (Z.R (A.time v t) z) := by
  funext a
  simp only [normalize,shift,sample,zero_add,Register.time_add,α.add,mul_inv_cancel_right]

theorem steady (p : Ultra) : Steady A (α.Attain A p) := by
  intro v x hx B hb F hf U hu
  have hh : normalize A (shift A v (normalize A x)) = normalize A (shift A v x) := by
    ext1 a
    simp [normalize,shift,mul_assoc]
  have h : (normalize A ∘ shift A v) ⁻¹' U ∈ 𝓝 (normalize A x) := by
    apply ((normalize_cont A).comp (shift_cont A v)).continuousAt
    rw [Function.comp_apply,hh]
    exact hu
  filter_upwards [hx _ hb _ ((hf.image (fun a => a+v)).insert v) _ h] with t ⟨E,he,hg⟩
  refine ⟨_,Z.pos_shift he (-(A.time v t)),fun y hy => ?_⟩
  let z := Z.R (-(A.time v t)) y
  have eq : y = Z.R (A.time v t) z := by simp [z,← Z.add,Z.zero]
  obtain ⟨_,hs,hv⟩ := hg z hy
  rw [eq,← shift_sample]
  refine ⟨hs v (Set.mem_insert ..),fun a ha => ?_,hv⟩
  rw [← Z.add,← Register.time_add]
  exact hs _ (.inr (Set.mem_image_of_mem _ ha))

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
