module
public import Katznelson.FlagInduction

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components NilBohr.Malcev

open NilBohr.Alweiss
variable {G : Type} [Group G] [TopologicalSpace G] {Λ : Subgroup G}
    (a : Actions (Option Λ) Λ) (hc : ∀ (t : Λ) x, a.A (some t) x = t.val * x * t.val⁻¹)

def rootLayer : Layer a Λ where
  e := MonoidHom.id G
  cont := continuous_id
  lattice := fun _ h => h
  b := a
  transport := fun _ => rfl
  conjugate := hc

theorem root_tower (u : G) : (rootLayer a hc).Topped u 0 := by
  let L := rootLayer a hc
  have : Subsingleton (G ⧸ L.group) := by
    constructor
    intro x y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.mpr ⟨g⁻¹*h,1,Λ.one_mem,mul_one _⟩
  exact ⟨Homeomorph.refl _,fun _ => Subsingleton.elim _ _,.base _⟩

variable [IsTopologicalGroup G] [CompactSpace (G ⧸ Λ)] [T2Space (G ⧸ Λ)]
  [T2Space G] [LocallyCompactSpace G] [ConnectedSpace G]
  [Group.IsNilpotent G] [DiscreteTopology Λ]

include hc in
theorem rational_flag (R : LocalRoots G) (hi : Injective (fun x : G => x*x)) (u : G) :
    ∃ (n : ℕ) (_ : GridChart Λ n) (T : (G ⧸ Λ) ≃ₜ (G ⧸ Λ)),
      (∀ x : G, T x = (↑(u * a.A none x) : G ⧸ Λ)) ∧ CircleTower n _ T := by
  let : Group.FG Λ := (Group.fg_iff_subgroup_fg Λ).mpr (lattice_fg Λ)
  obtain ⟨r,hr⟩ := Hirsch.bounded Λ
  obtain ⟨n,d,T,hT,h⟩ := (rootLayer a hc).induction u 0 R hi (root_tower a hc u) r hr
  exact ⟨n,d,T,hT,by rwa [zero_add] at h⟩

end Katznelson.Flag
end
