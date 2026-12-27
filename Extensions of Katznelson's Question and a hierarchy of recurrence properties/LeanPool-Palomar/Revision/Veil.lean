module
public import Revision.Hausdorff

/-! Furstenberg's coarser topology from simultaneous left translations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


def Veil (G : Type) := G
variable {G : Type} [Group G]
instance : Group (Veil G) := inferInstanceAs (Group G)
def tag : G ≃* Veil G := MulEquiv.refl _
def φ (x : G × G) : Veil G := tag (x.1⁻¹*x.2)

variable [TopologicalSpace G]
instance : TopologicalSpace (Veil G) := .coinduced (φ (G:=G)) inferInstance
theorem phi_quot : IsQuotientMap (φ (G:=G)) := by
  refine ⟨⟨rfl⟩,fun a => ⟨(1,tag.symm a),?_⟩⟩
  simp [φ]
theorem tag_cont : Continuous (tag (G:=G)) := by
  have he : (tag : G → Veil G) = φ ∘ fun x => (1,x) := by ext; simp [φ]
  rw [he]
  exact phi_quot.continuous.comp (continuous_const.prodMk continuous_id)

instance : ContinuousInv (Veil G) where
  continuous_inv := by
    rw [phi_quot.continuous_iff]
    have h : (Inv.inv : Veil G → Veil G) ∘ φ = φ ∘ Prod.swap := by
      ext ⟨x,y⟩
      simp [φ]
    rw [h]
    exact phi_quot.continuous.comp continuous_swap

class RightCont (G : Type) [Group G] [TopologicalSpace G] : Prop where
  cont (x : G) : Continuous fun y => y*x
  many : Dense {a : G | Continuous fun x => a*x}

instance [RightCont G] : SeparatelyContinuousMul (Veil G) := by
  constructor
  · intro a
    obtain ⟨x,rfl⟩ := tag.surjective a
    rw [phi_quot.continuous_iff]
    convert phi_quot.continuous.comp
      (((RightCont.cont x⁻¹).comp continuous_fst).prodMk (continuous_snd (X:=G) (Y:=G))) using 1
    ext ⟨u,v⟩
    simp [φ,mul_assoc]
  intro a
  obtain ⟨x,rfl⟩ := tag.surjective a
  rw [phi_quot.continuous_iff]
  convert phi_quot.continuous.comp
    ((continuous_fst (X:=G) (Y:=G)).prodMk ((RightCont.cont x).comp continuous_snd)) using 1
  ext ⟨u,v⟩
  simp [φ,mul_assoc]

end Katznelson.Hull
end
