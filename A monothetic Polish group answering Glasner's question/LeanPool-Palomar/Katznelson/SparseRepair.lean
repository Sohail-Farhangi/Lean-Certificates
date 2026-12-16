module
public import Katznelson.Repair
public import Katznelson.ChartNear

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Classical Submodule Module

variable {n d : ℕ} {Y : Type} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

theorem sparse_reset (C : (Fin n → ℝ) →ₗ[ℝ] Y) (hd : finrank ℝ Y ≤ d)
    (v : Fin n → ℝ) :
    ∃ T : Finset (Fin n), T.card ≤ d ∧
      ∃ u : Fin n → ℝ, u ∈ supported (fun _ => ℝ) T ∧ C (v+u) = 0 := by
  let b := Pi.basisFun ℝ (Fin n)
  obtain ⟨S,hS,he,hi⟩ := exists_linearIndependent ℝ (Set.range (C ∘ b))
  let : Fintype S := (Set.finite_range _ |>.subset hS).fintype
  choose i h using fun x : S => hS x.property
  let T := univ.image i
  have hc : T.card ≤ d :=
    card_image_le.trans (by rw [card_univ]; exact hi.fintype_card_le_finrank.trans hd)
  have hs : -C v ∈ span ℝ S := by
    rw [he,Set.range_comp,← map_span,b.span_eq,← LinearMap.range_eq_map]
    exact Submodule.neg_mem _ (C.mem_range_self _)
  have hs' : ∀ y ∈ span ℝ S, ∃ u : Fin n → ℝ,
      u ∈ supported (fun _ => ℝ) T ∧ C u = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      refine ⟨b (i ⟨x,hx⟩),fun j hj => ?_,h ⟨x,hx⟩⟩
      rw [show b = Pi.basisFun ℝ (Fin n) from rfl, Pi.basisFun_apply]
      exact Pi.single_eq_of_ne (fun hh => hj (mem_image.mpr ⟨_,mem_univ _,hh.symm⟩)) _
    | zero => exact ⟨0,fun _ _ => rfl,map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨a+b,fun j hj => by simp [ha j hj,hb j hj],map_add ..⟩
    | smul c x _ hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact ⟨c • a,fun j hj => by simp [ha j hj],map_smul ..⟩
  obtain ⟨u,hu,hc'⟩ := hs' _ hs
  exact ⟨T,hc,u,hu,by rw [map_add,hc',add_neg_cancel]⟩

namespace Stage
variable {m : ℕ} {κ : ℝ} {O : Outer m κ} (A : Stage O n)

theorem repaired (hk : 0 < κ) (hn : (d:ℝ) < (n:ℝ)*O.S.ν^2)
    (F : ((Fin A.M → ℝ) × Speakers n) →ₗ[ℝ] Y) (hd : finrank ℝ Y ≤ d) :
    ∃ u, F u = 0 ∧ ∀ x,
      dist (A.image (x+u)) (twist m 1 * A.image x) ≤ ((d:ℝ)+1)*κ := by
  let E := F.comp (LinearMap.inr ℝ (Fin A.M → ℝ) (Speakers n))
  let C := F.comp (LinearMap.inl ℝ (Fin A.M → ℝ) (Speakers n))
  obtain ⟨i,t,ht,he⟩ := axis_kernel E hd O.S.hn hn
  let u : Speakers n := (O.S.P : ℝ)⁻¹ • t
  have hp : 0 < (O.S.P:ℝ) := by exact_mod_cast O.S.hp
  have hu : F (0,u) = 0 := by
    change E u = 0
    unfold u
    rw [map_smul,ht,smul_zero]
  obtain ⟨T,hT,v,hv,hc⟩ := sparse_reset C hd (A.axis i)
  refine ⟨(A.axis i,u)+(v,0),?_,fun x => ?_⟩
  · rw [show (A.axis i,u)+(v,0) = (A.axis i+v,0)+(0,u) by ext <;> simp,
      map_add,hu,add_zero]
    exact hc
  rw [← add_assoc,add_mul,one_mul]
  refine (dist_triangle _ (A.image (x+(A.axis i,u))) _).trans
    (add_le_add ((A.image_small.bound T _ v hv).trans (by gcongr)) (A.image_push x.1 x.2 i u ?_))
  intro j
  have h : u j * O.S.P = t j := by
    simp only [u,Pi.smul_apply,smul_eq_mul]
    field_simp
  rw [h]
  exact he j

end Stage

end Katznelson.FiniteRotation
end
