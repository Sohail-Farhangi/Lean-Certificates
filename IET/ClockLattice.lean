module

public import IET.ClockLimits
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Module.Projective

/-!
# The two lattices and the finite part of the clock

All maps are defined by their effect on the original integer combinations.
The chosen extensions depend on a splitting. The phase moments below do
not depend on this choice.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter QuotientAddGroup
open scoped Topology

variable {G Δ Γ : Type*} [AddCommGroup G] [AddCommGroup Δ] [AddCommGroup Γ]

theorem Saturated.torsionFree {L : AddSubgroup G} (hs : Saturated L) :
    Module.IsTorsionFree ℤ (G ⧸ L) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro b x hx
  by_cases hb : b = 0
  · exact Or.inl hb
  obtain ⟨a,rfl⟩ := mk'_surjective L x
  rw [← map_zsmul] at hx
  exact .inr ((eq_zero_iff a).mpr (hs b hb a ((eq_zero_iff _).mp hx)))

theorem finite_quotient [Module.Finite ℤ G] (L : AddSubgroup G) :
    Module.Finite ℤ (G ⧸ L) :=
  Module.Finite.of_surjective (mk' L).toIntLinearMap (mk'_surjective L)

theorem Saturated.free [Module.Finite ℤ G] {L : AddSubgroup G} (hs : Saturated L) :
    Module.Free ℤ (G ⧸ L) := by
  let _ := finite_quotient L
  let _ := hs.torsionFree
  exact Module.free_of_finite_type_torsion_free'

theorem section_exists (π : Δ →+ Γ) (hs : Function.Surjective π) [Module.Free ℤ Γ] :
    ∃ s : Γ →+ Δ, ∀ y, π (s y) = y := by
  obtain ⟨s,he⟩ := π.toIntLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  exact ⟨s.toAddMonoidHom,fun y => DFunLike.congr_fun he y⟩

/-- A lattice with an explicitly split quotient is the product of the
kernel and that quotient. -/
def split (π : Δ →+ Γ) (s : Γ →+ Δ) (hs : ∀ y, π (s y) = y) : Δ ≃+ π.ker × Γ where
  toFun a := (⟨a - s (π a), by rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩, π a)
  invFun p := p.1.val + s p.2
  left_inv a := sub_add_cancel _ _
  right_inv p := by
    rcases p with ⟨⟨x,hx⟩,y⟩
    change π x = 0 at hx
    simp [hx,hs]
  map_add' a b := by
    apply Prod.ext
    · apply Subtype.ext
      change a + b - s (π (a+b)) = a - s (π a) + (b - s (π b))
      rw [map_add,map_add]
      abel
    · exact map_add π a b

theorem split_snd (π : Δ →+ Γ) (s : Γ →+ Δ) (hs : ∀ y, π (s y) = y) (a : Δ) :
    (split π s hs a).2 = π a := rfl

def through {L M : AddSubgroup G} (hle : L ≤ M) : (G ⧸ L) →+ (G ⧸ M) :=
  lift L (mk' M) (by rw [ker_mk']; exact hle)

theorem through_mk {L M : AddSubgroup G} (hle : L ≤ M) (a : G) :
    through hle (mk' L a) = mk' M a := rfl

theorem through_surjective {L M : AddSubgroup G} (hle : L ≤ M) :
    Function.Surjective (through hle) := by
  intro x
  obtain ⟨a,rfl⟩ := mk'_surjective M x
  exact ⟨mk' L a,rfl⟩

variable (h : ℕ → G →+ ℤ) (r : G →+ ℝ)

abbrev Full := G ⧸ exactRel h
abbrev Diffuse := G ⧸ stable h
abbrev Times := G ⧸ r.ker

abbrev fullMap := mk' (exactRel h)
abbrev diffuseMap := mk' (stable h)
abbrev timeMap := mk' r.ker

def clock : Times r →+ ℝ := lift r.ker r le_rfl

theorem clock_mk (a : G) : clock r (timeMap r a) = r a := rfl

theorem clock_injective : Function.Injective (clock r) :=
  (injective_lift_iff _ r le_rfl).mpr rfl

/-- The remaining primitive subgroup of the full lattice is ker(drop). -/
def drop : Full h →+ Diffuse h := through (exact_le_stable h)

theorem drop_mk (a : G) : drop h (fullMap h a) = diffuseMap h a := rfl

theorem drop_surjective : Function.Surjective (drop h) := through_surjective _

variable {h r}

def Scales.project (s : Scales h r) : Full h →+ Times r := through s.exact_le

theorem Scales.project_mk (s : Scales h r) (a : G) :
    s.project (fullMap h a) = timeMap r a := rfl

theorem Scales.project_surjective (s : Scales h r) :
    Function.Surjective s.project := through_surjective _

theorem Scales.project_drop (s : Scales h r) (x : Full h) :
    through s.stable_le (drop h x) = s.project x := by
  obtain ⟨a,rfl⟩ := mk'_surjective (exactRel h) x
  rfl

theorem Scales.ker_le (s : Scales h r) : (drop h).ker ≤ s.project.ker := by
  intro x hx
  change drop h x = 0 at hx
  rw [AddMonoidHom.mem_ker, ← s.project_drop, hx, map_zero]

variable [Module.Finite ℤ G]

theorem Scales.splitting (s : Scales h r) :
    ∃ e : Full h ≃+ s.project.ker × Times r, ∀ x, (e x).2 = s.project x := by
  let _ := (clock_saturated r).free
  obtain ⟨i,hi⟩ := section_exists s.project s.project_surjective
  exact ⟨split s.project i hi, fun x => rfl⟩

/-- Extend the eventual integer height to the full lattice. -/
theorem extension_exists (h : ℕ → G →+ ℤ) :
    ∃ t : Full h →+ ℤ, ∀ a : stable h, t (fullMap h a.val) = height h a := by
  let _ := (stable_saturated h).free
  obtain ⟨i,hi⟩ := section_exists (diffuseMap h) (mk'_surjective _)
  let p : G →+ stable h := (AddMonoidHom.id G - i.comp (diffuseMap h)).codRestrict
    (stable h) (by
      intro a
      apply (eq_zero_iff _).mp
      change diffuseMap h (a - i (diffuseMap h a)) = 0
      rw [map_sub,hi,sub_self])
  have hp (a : stable h) : p a.val = a := by
    apply Subtype.ext
    change a.val - i (diffuseMap h a.val) = a.val
    rw [show diffuseMap h a.val = 0 from (eq_zero_iff _).mpr a.property, map_zero, sub_zero]
  have he : exactRel h ≤ ((height h).comp p).ker := by
    intro a ha
    let b : stable h := ⟨a,exact_le_stable h ha⟩
    change height h (p b.val) = 0
    rw [hp,height_zero_iff]
    exact ha
  refine ⟨lift (exactRel h) ((height h).comp p) he,?_⟩
  intro a
  change height h (p a.val) = height h a
  rw [hp]

omit [Module.Finite ℤ G] in
theorem extension_separates {t : Full h →+ ℤ}
    (ht : ∀ a : stable h, t (fullMap h a.val) = height h a)
    (x : Full h) (hd : drop h x = 0) (hz : t x = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := mk'_surjective (exactRel h) x
  have ha : a ∈ stable h := (eq_zero_iff a).mp hd
  exact (eq_zero_iff a).mpr ((height_zero_iff h ⟨a,ha⟩).mp ((ht ⟨a,ha⟩).symm.trans hz))

end IET.Clock

end
