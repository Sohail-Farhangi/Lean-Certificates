module

public import NilBohr.ComponentsLie
public import NilBohr.ComponentsPolynomial

/-!
# Reduction of Theorem 4.1 to the connected case

At the coset xΓ conjugate the translating element by x. Some positive
power of the result lies in G⁰Γ. Write this power as a = u b, where
u lies in G⁰ and b in Γ. The affine map v ↦ u (b v b⁻¹) on G⁰
has orbit aⁿ b⁻ⁿ at the identity. Its image in G/Γ is the desired
subsequence. The arithmetic filter allows division by the fixed power.

This argument works without a minimality hypothesis.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Filter Function Set Subgroup Arithmetic TopologicalReturnTimes
open scoped Topology Manifold ContDiff

theorem word_step {G : Type} [Group G] (u b : G) (n : ℕ) :
    word (u * b) b (n+1) = u * (b * word (u * b) b n * b⁻¹) := by
  rw [word,word,pow_succ',pow_succ' b,mul_inv_rev]
  simp only [mul_assoc]

/-- Returns to the identity coset for the given translator a, using a
connected open normal subgroup. -/
theorem power_convergence (h : ConnectedInput) (M : Nilrotation)
    [IsTopologicalGroup M.G] (H : Subgroup M.G) [H.Normal] [ConnectedSpace H]
    (ho : IsOpen (H : Set M.G)) (a : M.G) :
    Tendsto (fun n : ℕ => ((a ^ n : M.G) : M.G ⧸ M.Γ))
      arithmeticFilter (𝓝 ((1 : M.G) : M.G ⧸ M.Γ)) := by
  obtain ⟨q,hq,b,hb,hmem⟩ := power_mod_lattice H M.Γ ho a
  obtain ⟨chart,lie⟩ := open_lie M.E H ho
  let : DiscreteTopology (M.Γ.subgroupOf H) := discrete_restriction H M.Γ
  let : CompactSpace (H ⧸ M.Γ.subgroupOf H) := compact_restriction H M.Γ ho
  let : SecondCountableTopology H :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let N : Nilrotation := {
    E := M.E
    G := H
    Γ := M.Γ.subgroupOf H
    g := 1
  }
  let f : ℕ → H := fun n => ⟨word (a ^ q) b n,word_mem H hmem n⟩
  have hf : PolynomialOrbit f := polynomial_subgroup H f (polynomial_word _ _)
  have h0 : f 0 = 1 := Subtype.ext (by simp [f, word])
  have ht : Tendsto (fun n => ((f n : H) : H ⧸ M.Γ.subgroupOf H))
      arithmeticFilter (𝓝 ((1 : H) : H ⧸ M.Γ.subgroupOf H)) := h N f h0 hf
  apply tendsto_of_subsequence hq
  apply ((incl_cont H M.Γ).continuousAt.tendsto.comp ht).congr
  intro n
  change ((word (a ^ q) b n : M.G) : M.G ⧸ M.Γ) = ((a ^ (q*n) : M.G) : M.G ⧸ M.Γ)
  rw [word,pow_mul]
  apply QuotientGroup.eq.mpr
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  exact M.Γ.pow_mem hb _

/-- The connected-component reduction for arbitrary compact nilmanifolds. -/
theorem identity_convergence (h : ConnectedInput) (M : Nilrotation) (a : M.G) :
    Tendsto (fun n : ℕ => ((a ^ n : M.G) : M.G ⧸ M.Γ))
      arithmeticFilter (𝓝 ((1 : M.G) : M.G ⧸ M.Γ)) := by
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let : (connectedComponentOfOne M.G).Normal := component_normal
  let : ConnectedSpace (connectedComponentOfOne M.G) := component_connected
  exact power_convergence h M (connectedComponentOfOne M.G) (component_open M.E) a

/-- Pointwise arithmetic returns at any starting coset. -/
theorem point_convergence (h : ConnectedInput) (M : Nilrotation) (x : M.G) :
    Tendsto (fun n : ℕ => ((M.g ^ n * x : M.G) : M.G ⧸ M.Γ))
      arithmeticFilter (𝓝 (x : M.G ⧸ M.Γ)) := by
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let p : M.G ⧸ M.Γ → M.G ⧸ M.Γ := fun y => x • y
  have hp : Continuous p := continuous_const_smul _
  have he : p ((1 : M.G) : M.G ⧸ M.Γ) = (x : M.G ⧸ M.Γ) := by
    change ((x * 1 : M.G) : M.G ⧸ M.Γ) = _
    rw [mul_one]
  have ht := identity_convergence h M (x⁻¹ * M.g * x)
  apply ((hp.tendsto' _ _ he).comp ht).congr
  intro n
  change ((x * (x⁻¹ * M.g * x) ^ n : M.G) : M.G ⧸ M.Γ) = _
  have horb : x * (x⁻¹ * M.g * x) ^ n = M.g ^ n * x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,pow_succ]; group
  rw [horb]

theorem returns (h : ConnectedInput) {X : Type} [TopologicalSpace X]
    {T : X ≃ₜ X} (hT : IsNil X T) (x : X) : HasSpecialReturnNeighborhoods T x := by
  obtain ⟨M,e,he⟩ := hT
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective (e x)
  have horb (n : ℕ) : e (T^[n] x) = ((M.g ^ n * a : M.G) : M.G ⧸ M.Γ) := by
    induction n with
    | zero => simpa using ha.symm
    | succ n ih =>
      rw [iterate_succ_apply',he,ih,pow_succ',mul_assoc]
      rfl
  apply hasSpecialReturnNeighborhoods_of_tendsto
  have he' : e.symm (a : M.G ⧸ M.Γ) = x := by rw [ha,e.symm_apply_apply]
  apply ((e.symm.continuous.tendsto' _ _ he').comp (point_convergence h M a)).congr
  intro n
  rw [comp_apply,← horb,e.symm_apply_apply]

/-- Theorem 4.1 follows from the connected polynomial return statement. -/
theorem theorem41 (h : ConnectedInput) : Theorem41 IsNil := by
  intro X _ _ _ _ T hT _ x
  exact returns h hT x

end NilBohr.NilSystems.Components
