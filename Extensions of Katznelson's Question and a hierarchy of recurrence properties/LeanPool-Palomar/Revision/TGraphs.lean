module
public import Revision.TFresh
public import Revision.TShearBound

/-! The two-graph approximation with finite reservations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ} {i j : Fin n}
theorem graph_stage (hij : i < j) (d : Token) (K : Finset (Item n))
    {q : ℕ} (hq : 2 ≤ q) {U : Set (Motion (X n))} (hu : U ∈ 𝓝 (J j d)) :
    ∃ τ, Tri τ 0 ∧ tilt τ (D n) = D n ∧ (∀ k ∈ K, tilt τ (J k.1 k.2) = J k.1 k.2) ∧
      ∃ (A B : Network q) (r : ℕ), ∀ a b, A.E a b → ∀ u v, B.E u v →
        tilt τ (J i (joint A B r a b u v)) ∈ U := by
  obtain ⟨ε,he,H⟩ := trial hu
  obtain ⟨r,hr,hr'⟩ := fresh K he
  obtain ⟨m,hm,g,hg,hg'⟩ := sign_lift d
  obtain ⟨δ,hd,h⟩ := multiple hg he
  obtain ⟨A,B,f,hf,good⟩ := lemma14_1 hq hm hd
  let F := g ∘ f ∘ scan A B r
  have hc : Continuous F := hg.comp (hf.comp (scan_cont ..))
  refine ⟨shear hij hc,shear_tri hij hc,shear_D hij hc,fun k hk => shear_J hij hc _ _ ?_,
    A,B,r,fun a b hab u v huv => H _ _ (shear_bound hij hc _ d he ?_ ?_)⟩
  · intro x
    simp [F,map_mul,scan_skip A B r k.2 (hr k hk)]
  · intro x
    exact hr' _ _ (fun z hz => by rw [Pi.mul_apply,early _ _ _ _ _ _ _ _ hz,one_mul])
  intro y z
  simp only [F,Function.comp_apply,scan_joint,← hg']
  exact h _ _ (good a b hab u v huv _ _) z

end Katznelson.Stack
end
