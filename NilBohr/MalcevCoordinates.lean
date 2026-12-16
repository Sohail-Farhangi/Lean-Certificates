module

public import NilBohr.MalcevInduction
public import NilBohr.MalcevSmooth

/-! # Global Malcev coordinates by induction on the lattice -/

@[expose] public section
noncomputable section
namespace NilBohr.Malcev

open NilSystems.Components Function Multiplicative
open scoped ContDiff

def Coordinates (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (e : G ≃ₜ E), Poly e.symm ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (f : F → G), Continuous f → Poly f → ContDiff ℝ ∞ (e ∘ f)

variable {G : Type} [Group G] [TopologicalSpace G]

theorem Coordinates.trivial [Subsingleton G] : Coordinates G := by
  let E := Fin 0 → ℝ
  let e : G ≃ₜ E :=
    { toFun := fun _ => 0
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact ⟨E, inferInstance, inferInstance, inferInstance, e,
    ⟨0,fun _ => rfl⟩,fun _ _ _ _ _ _ _ => contDiff_const⟩

variable [IsTopologicalGroup G] [Group.IsNilpotent G]

theorem Coordinates.extend {q : G →* Multiplicative ℝ} {σ : Multiplicative ℝ →* G}
    (hq : Continuous q) (hc : Continuous σ) (hs : ∀ t, q (σ t) = t)
    (ih : Coordinates q.ker) : Coordinates G := by
  obtain ⟨E,_,_,_,e,he,hf⟩ := ih
  let b : G ≃ₜ ℝ × E :=
    { toFun := fun x => ((q x).toAdd,e (Split.project hs x))
      invFun := fun t => σ (ofAdd t.1) * (e.symm t.2).val
      left_inv := fun x => by
        simp only [ofAdd_toAdd,e.symm_apply_apply,Split.project,mul_inv_cancel_left]
      right_inv := by
        rintro ⟨t,x⟩
        have ht : q (σ (ofAdd t) * (e.symm x).val) = ofAdd t := by
          rw [map_mul,hs,show q (e.symm x).val = 1 from (e.symm x).property,mul_one]
        refine Prod.ext (congrArg toAdd ht) ?_
        have hp : Split.project hs (σ (ofAdd t) * (e.symm x).val) = e.symm x := by
          apply Subtype.ext
          simp only [Split.project,ht,inv_mul_cancel_left]
        exact (congrArg e hp).trans (e.apply_symm_apply x)
      continuous_toFun := (continuous_toAdd.comp hq).prodMk
        (e.continuous.comp (Split.project_cont hq hc hs))
      continuous_invFun := (hc.comp (continuous_ofAdd.comp continuous_fst)).mul
        (continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd)) }
  refine ⟨ℝ × E, inferInstance, inferInstance, inferInstance, b, ?_, ?_⟩
  · have h : Poly (ofAdd : ℝ → Multiplicative ℝ) := by
      refine ⟨2,fun u v t => ?_⟩
      apply toAdd.injective
      simp only [D,toAdd_mul,toAdd_inv,toAdd_ofAdd,toAdd_one]
      abel
    exact ((h.map σ).comp (AddMonoidHom.fst ℝ E)).mul
      ((he.map q.ker.subtype).comp (AddMonoidHom.snd ℝ E))
  · intro F _ _ _ f h1 h2
    exact ((h2.map q).smooth (hq.comp h1)).prodMk
      (hf F _ ((Split.project_cont hq hc hs).comp h1) (proj_poly hs h2))

variable [T2Space G] [LocallyCompactSpace G] [ConnectedSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]

theorem coordinates_induction (R : LocalRoots G) (hi : Injective (fun x : G => x*x))
    (n : ℕ) (hn : Hirsch.Bound Γ n) : Coordinates G := by
  induction n generalizing G with
  | zero =>
    have : Finite Γ := hn
    let : CompactSpace G := compact_finite Γ
    have : Subsingleton G := compact_trivial R hi
    exact Coordinates.trivial
  | succ n ih =>
    rcases finite_or_infinite Γ with hfin|hinf
    · let : CompactSpace G := compact_finite Γ
      have : Subsingleton G := compact_trivial R hi
      exact Coordinates.trivial
    let : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr (lattice_fg Γ)
    obtain ⟨p,hp⟩ := Hirsch.surjection Γ
    obtain ⟨q,hq,he⟩ := extend_lattice Γ p
    obtain ⟨s,hc,hs,_,_,_,⟨S⟩,⟨e⟩,_⟩ := adapted Γ p hp q hq he R
    let : DiscreteTopology (Γ.subgroupOf q.ker) := discrete_restriction _ _
    have hi' : Injective (fun x : q.ker => x*x) := fun x y h =>
      Subtype.ext (hi (congrArg Subtype.val h))
    exact Coordinates.extend hq hc hs (ih _ S hi' ((hn p hp).congr e))

include Γ in
theorem has_coordinates (R : LocalRoots G) (hi : Injective (fun x : G => x*x)) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (e : G ≃ₜ E), ContDiff ℝ ∞ (fun x : E × E => e (e.symm x.1 * e.symm x.2)) ∧
      ContDiff ℝ ∞ (fun x : E => e (e.symm x)⁻¹) ∧
      ∀ c : G →* G, Continuous c → ContDiff ℝ ∞ (fun x => e (c (e.symm x))) := by
  let : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr (lattice_fg Γ)
  obtain ⟨n,hn⟩ := Hirsch.bounded Γ
  obtain ⟨E,_,_,_,e,he,hf⟩ := coordinates_induction Γ R hi n hn
  refine ⟨E, inferInstance, inferInstance, inferInstance, e, ?_, ?_, ?_⟩
  · exact hf (E × E) (fun x => e.symm x.1 * e.symm x.2)
      ((e.symm.continuous.comp continuous_fst).mul (e.symm.continuous.comp continuous_snd))
      ((he.comp (AddMonoidHom.fst E E)).mul (he.comp (AddMonoidHom.snd E E)))
  · exact hf E _ e.symm.continuous.inv he.inv
  · exact fun c hc => hf E _ (hc.comp e.symm.continuous) (he.map c)

end NilBohr.Malcev
