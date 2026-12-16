module
public import Katznelson.Noise

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components

variable {I G : Type} [Group G] [TopologicalSpace G] {Γ : Subgroup G}

structure Actions (I : Type) (Γ : Subgroup G) where
  A : I → G →* G
  cont : ∀ i, Continuous (A i)
  preserves : ∀ i x, x ∈ Γ → A i x ∈ Γ
  dies : Dies A

def restrict (A : I → G →* G) (H : Subgroup G) (h : ∀ i x, x ∈ H → A i x ∈ H)
    (i : I) : H →* H :=
  ((A i).comp H.subtype).codRestrict H fun x => h i x.val x.property

def Actions.onKernel (a : Actions I Γ) {f : G →* Multiplicative ℝ}
    (h : ∀ i x, f (a.A i x) = f x) : Actions I (Γ.subgroupOf f.ker) :=
  let hh : ∀ i x, x ∈ f.ker → a.A i x ∈ f.ker :=
    fun i x hx => (h i x).trans hx
  { A := restrict a.A f.ker hh
    cont := fun i => ((a.cont i).comp continuous_subtype_val).subtype_mk _
    preserves := fun i x hx => a.preserves i x.val hx
    dies := a.dies.comap f.ker.subtype Subtype.val_injective (fun _ _ => rfl) }

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [CompactSpace (G ⧸ Γ)]

/-- Two real characters agreeing on a cocompact subgroup agree everywhere. -/
theorem real_ext (f g : G →* Multiplicative ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Γ, f x = g x) : f = g := by
  let d (x : G) := (f x).toAdd - (g x).toAdd
  have hd : Continuous d := (continuous_toAdd.comp hf).sub (continuous_toAdd.comp hg)
  obtain ⟨K,hK,h1,hcov⟩ := covering_set Γ
  obtain ⟨u,_,hu⟩ := hK.exists_isMaxOn ⟨1,interior_subset h1⟩ hd.continuousOn
  have hmax (x : G) : d x ≤ d u := by
    obtain ⟨v,hv,y,hy,rfl⟩ := hcov x
    have he : d (v*y) = d v := by simp [d,h y hy]
    exact he.le.trans (hu (interior_subset hv))
  apply DFunLike.ext
  intro x
  apply toAdd.injective
  have hm := hmax (u*x)
  have hn := hmax (u*x⁻¹)
  simp only [d,map_mul,map_inv,toAdd_mul,toAdd_inv] at hm hn
  linarith

variable [Group.IsNilpotent G] [T2Space G] [ConnectedSpace G] [DiscreteTopology Γ] [Infinite Γ]

theorem Actions.invariant (a : Actions I Γ) :
    ∃ (p : Γ →* Multiplicative ℤ), Surjective p ∧
    ∃ q : G →* Multiplicative ℝ, Continuous q ∧
      (∀ x : Γ, (q x.val).toAdd = ((p x).toAdd : ℝ)) ∧ ∀ i x, q (a.A i x) = q x := by
  let : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr (lattice_fg Γ)
  let B := restrict a.A Γ a.preserves
  have hB : Dies B := a.dies.comap Γ.subtype Subtype.val_injective (fun _ _ => rfl)
  obtain ⟨p,hp,hi⟩ := fixed_surjection hB
  obtain ⟨q,hq,he⟩ := extend_lattice Γ p
  refine ⟨p,hp,q,hq,he,fun i => DFunLike.congr_fun
    (real_ext (Γ := Γ) (q.comp (a.A i)) q (hq.comp (a.cont i)) hq ?_)⟩
  intro x hx
  apply toAdd.injective
  change (q (B i ⟨x,hx⟩).val).toAdd = (q (⟨x,hx⟩ : Γ).val).toAdd
  rw [he,hi,he]

end Katznelson.Flag
end
