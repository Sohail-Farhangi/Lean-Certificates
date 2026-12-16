module
public import Katznelson.Axis

/-! The small-step conclusion, independently of the choice of the
main moves on the resettable part of the group. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {n r d L : ℕ} {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)]
  {W : Type} [AddCommGroup W]

def Steps (L : ℕ) (v : Fin n → (∀ i, A i)) (w : Fin n → W) (r : ℕ) :
    Set ((∀ i, A i) × W) :=
  {e | ∃ (p : Axis n r) (T : Finset ι) (u : ∀ i, A i),
    T.card ≤ L ∧ u ∈ supported A T ∧ e = (v p.lead - u, p.delta w)}

def Passes {G : Type} [AddCommGroup G] (d : ℕ) (η : ℝ) (E : Set G) :=
  ∀ γ : G →+ Target d, ∃ e ∈ E, ‖γ e‖ < η

theorem steps_pass (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, ∀ r : ℕ, ∃ n : ℕ, 0 < n ∧
    ∀ {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, AddCommGroup (A i)]
      {W : Type} [AddCommGroup W] (v : Fin n → (∀ i, A i)) (w : Fin n → W),
      Passes d η (Steps L v w r) := by
  obtain ⟨L,hL⟩ := adjust d (half_pos hη)
  refine ⟨L,fun r => ?_⟩
  obtain ⟨n,hn,h⟩ := cluster d r (half_pos hη)
  refine ⟨n,hn,?_⟩
  intro ι _ A _ W _ v w γ
  let α := γ.comp (AddMonoidHom.inl (∀ i, A i) W)
  let β := γ.comp (AddMonoidHom.inr (∀ i, A i) W)
  obtain ⟨p,hp⟩ := h (fun i => β (w i))
  obtain ⟨T,hT,hu⟩ := hL α
  obtain ⟨u,hu,hv⟩ := hu (v p.lead)
  refine ⟨_,⟨p,T,u,hT,hu,rfl⟩,?_⟩
  have hw : ‖β (p.delta w)‖ < η / 2 := by
    unfold Axis.delta at *
    rw [map_sum]
    simp_rw [map_sub]
    exact hp
  have hγ (x y) : γ (x,y) = α x + β y := by
    change γ (x,y) = γ (x,0) + γ (0,y)
    rw [← map_add]; simp
  rw [hγ]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Katznelson.FiniteRotation
end
