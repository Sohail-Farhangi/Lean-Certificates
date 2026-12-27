module
public import Revision.UMProd

/-! The simultaneous open-set test and a finite coloring from a compact group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



variable {G D : Type} [Group G] [TopologicalSpace G] [Group D]

def Selects (φ : D →* G) (J : G) := ∀ {H Q : Type} [Group H] [Group Q]
    [TopologicalSpace Q] [CompactSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [SecondCountableTopology Q] (π : H →* D), Surjective π → ∀ ψ : H →* Q,
    ∀ U ∈ 𝓝 J, ∀ V ∈ 𝓝 (1:Q), ∃ h, φ (π h) ∈ U ∧ ψ h ∈ V

def Pairs (φ : D →* G) (J : G) := ∀ U ∈ 𝓝 J, ∀ q : ℕ, 2 ≤ q → ∀ c : D → Fin q,
    ∃ a b d e, c a = c b ∧ c d = c e ∧ φ (b*a⁻¹*(e*d⁻¹)) ∈ U

theorem palette {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] {V : Set Q} (hv : V ∈ 𝓝 1) :
    ∃ q : ℕ, 2 ≤ q ∧ ∃ c : Q → Fin q, ∀ a b, c a = c b → b*a⁻¹ ∈ V := by
  classical
  have hu (x : Q) : ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, b*a⁻¹ ∈ V := by
    have h : Continuous (fun z : Q × Q => z.2*z.1⁻¹) :=
      continuous_snd.mul continuous_fst.inv
    obtain ⟨A,ha,B,hb,he⟩ := mem_nhds_prod_iff.mp
      (h.continuousAt (x:=(x,x)) (show V ∈ 𝓝 (x*x⁻¹) by simpa using hv))
    exact ⟨A ∩ B,inter_mem ha hb,fun _ h _ k => he (a:=(_, _)) ⟨h.1,k.2⟩⟩

  choose W hw he using hu
  obtain ⟨F,hF⟩ := CompactSpace.elim_nhds_subcover W hw
  have hh (x : Q) : ∃ z : F, x ∈ W z.val := by
    obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp (show x ∈ ⋃ z ∈ F, W z by rw [hF]; trivial)
    exact ⟨⟨z,hz⟩,hx⟩
  choose f hf using hh
  let c := Fintype.equivFin (↥F)
  refine ⟨Fintype.card (↥F) + 2,by omega,fun x => Fin.castAdd 2 (c (f x)),?_⟩
  intro a b h
  have heq := congrArg Fin.val h
  have he' : f a = f b := c.injective (Fin.ext heq)
  exact he _ _ (hf a) _ (by rw [he']; exact hf b)

end Katznelson.Lifting
end
