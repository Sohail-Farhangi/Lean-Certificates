module
public import Katznelson.SparseRepair

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin Submodule

/-- Lemma 8.1 before quotienting the coordinates. Each main
displacement may be prescribed arbitrarily. -/
theorem prescribed_repair {D n d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (hn : (d:ℝ) < (n:ℝ)*ν^2) (v : Fin n → Fin D → ℝ)
    (L : Submodule ℝ ((Fin D → ℝ) × (Fin n → ℝ)))
    (hd : Module.finrank ℝ (((Fin D → ℝ) × (Fin n → ℝ)) ⧸ L) ≤ d) :
    ∃ (i : Fin n) (w : Fin n → ℝ) (S : Finset (Fin D)) (u : Fin D → ℝ),
      (∀ j, |w j - (lead (some i) j : ℝ)| < ν) ∧ S.card ≤ d ∧
      u ∈ supported (fun _ => ℝ) S ∧ (v i + u,w) ∈ L := by
  let E := L.mkQ.comp (LinearMap.inr ℝ (Fin D → ℝ) (Fin n → ℝ))
  let C := L.mkQ.comp (LinearMap.inl ℝ (Fin D → ℝ) (Fin n → ℝ))
  obtain ⟨i,w,hw,he⟩ := axis_kernel_strict E hd hν hn
  obtain ⟨S,hS,u,hu,hc⟩ := sparse_reset C hd (v i)
  refine ⟨i,w,S,u,he,hS,hu,?_⟩
  have hh : L.mkQ (v i + u,w) = 0 := by
    rw [show (v i + u,w) = (v i + u,0) + (0,w) by simp,map_add]
    change C (v i + u) + E w = 0
    rw [hc,hw,zero_add]
  exact (Submodule.Quotient.mk_eq_zero L).mp hh

end Katznelson.FiniteRotation
end
