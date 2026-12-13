module
public import Szemeredi.Density

/-! # The role of a nontrivial kernel in the coset obstruction -/
@[expose] public section
noncomputable section
open Set
namespace Szemeredi.QuotientObstruction

variable {G H : Type*} [Group G] [Group H]

def NoCoset (B : Set G) :=
  ∀ (w : G) (N : Subgroup G) [N.Normal], N ≠ ⊥ → ∃ z ∈ N, w*z ∉ B

theorem kernel_coset (π : G →* H) (D : Set H) {w : G} (hw : w ∈ π ⁻¹' D) :
    ∀ z ∈ π.ker, w*z ∈ π ⁻¹' D := by
  intro z hz
  rw [mem_preimage,map_mul,MonoidHom.mem_ker.mp hz,mul_one]
  exact hw

theorem NoCoset.no_pullback {B : Set G} (hb : NoCoset B)
    (π : G →* H) (hp : ¬Function.Injective π) (D : Set H) (hd : (π ⁻¹' D).Nonempty) :
    ¬π ⁻¹' D ⊆ B := by
  obtain ⟨w,hw⟩ := hd
  obtain ⟨z,hz,hbad⟩ := hb w π.ker (mt π.ker_eq_bot_iff.mp hp)
  exact fun hs => hbad (hs (kernel_coset π D hw z hz))

theorem NoCoset.no_positive [Countable H] {B : Set G} (hb : NoCoset B)
    (π : G →* H) (hp : ¬Function.Injective π) (hs : Function.Surjective π)
    (D : Set H) (hd : 0 < dmp D) : ¬π ⁻¹' D ⊆ B := by
  apply hb.no_pullback π hp D
  have hn : D.Nonempty := Set.nonempty_iff_ne_empty.mpr (by rintro rfl; simp at hd)
  obtain ⟨y,hy⟩ := hn
  obtain ⟨w,rfl⟩ := hs y
  exact ⟨w,hy⟩

/-- The embedding at integer height zero. -/
def inclusion (G : Type*) [Group G] : G →* G × Multiplicative ℤ where
  toFun g := (g,Multiplicative.ofAdd 0)
  map_one' := rfl
  map_mul' := fun _ _ => Prod.ext rfl (one_mul (1 : Multiplicative ℤ)).symm

theorem inclusion_injective : Function.Injective (inclusion G) :=
  fun _ _ h => congrArg Prod.fst h

def above (B : Set G) : Set (G × Multiplicative ℤ) :=
  {z | z.1 ∈ B ∧ z.2.toAdd = 0 ∨ 0 < z.2.toAdd}

theorem preimage_above (B : Set G) : inclusion G ⁻¹' above B = B := by
  ext g
  change ((g ∈ B ∧ (0 : ℤ) = 0) ∨ (0 : ℤ) < 0) ↔ _
  simp

theorem thick_above (B : Set G) : RightThick (above B) := by
  intro F
  let N := F.sup (fun z => z.2.toAdd.natAbs)
  refine ⟨(1,Multiplicative.ofAdd ((N : ℤ)+1)),fun a ha => Or.inr ?_⟩
  have h : a.2.toAdd.natAbs ≤ N := Finset.le_sup (f := fun z => z.2.toAdd.natAbs) ha
  change (0 : ℤ) < a.2.toAdd + (N + 1)
  omega

local instance mult_countable : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)

theorem pullback_of_density_one [Countable G] (B : Set G) :
    ∃ D : Set (G × Multiplicative ℤ), inclusion G ⁻¹' D = B ∧ RightThick D ∧ dmp D = 1 :=
  ⟨above B,preimage_above B,thick_above B,(dmp_one_iff _).mpr (thick_above B)⟩

end Szemeredi.QuotientObstruction
