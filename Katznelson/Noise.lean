module
public import NilBohr.MalcevCoordinates

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components

variable {I G H : Type} [Group G] [Group H]

def actionWord (A : I → G →* G) : List I → G → G
  | [],x => x
  | i::w,x => let y := actionWord A w x; A i y * y⁻¹

def Dies (A : I → G →* G) : Prop :=
  ∃ k : ℕ, ∀ w : List I, w.length = k → ∀ x, actionWord A w x = 1

theorem action_map {A : I → G →* G} {B : I → H →* H} (e : H →* G)
    (he : ∀ i x, e (B i x) = A i (e x)) (w : List I) (x : H) :
    e (actionWord B w x) = actionWord A w (e x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [actionWord,map_mul,map_inv,he,ih]

theorem Dies.comap {A : I → G →* G} (h : Dies A) {B : I → H →* H}
    (e : H →* G) (hi : Injective e) (he : ∀ i x, e (B i x) = A i (e x)) : Dies B := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun w hw x => hi ?_⟩
  rw [action_map e he,map_one,hk w hw]

variable {A : I → G →* G}

/-- Take a last nonvanishing integral difference. -/
theorem fixed_integral (k : ℕ) (p : G →* Multiplicative ℤ) (hn : ∃ x, p x ≠ 1)
    (hk : ∀ w : List I, w.length = k → ∀ x, p (actionWord A w x) = 1) :
    ∃ f : G →* Multiplicative ℤ, (∃ x, f x ≠ 1) ∧ ∀ i x, f (A i x) = f x := by
  induction k generalizing p with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    exact (hx (hk [] rfl x)).elim
  | succ k ih =>
    by_cases h : ∀ i x, p (A i x) = p x
    · exact ⟨p,hn,h⟩
    push Not at h
    obtain ⟨i,x,hx⟩ := h
    let q := (p.comp (A i)) / p
    refine ih q ⟨x,div_ne_one.mpr hx⟩ ?_
    intro w hw y
    simpa only [actionWord,map_mul,map_inv,q,MonoidHom.mul_apply,MonoidHom.inv_apply,MonoidHom.comp_apply,
      div_eq_mul_inv] using hk (i::w) (by simp [hw]) y

open Subgroup in
theorem fixed_surjection [Group.FG G] [Group.IsNilpotent G] [Infinite G] (h : Dies A) :
    ∃ p : G →* Multiplicative ℤ, Surjective p ∧ ∀ i x, p (A i x) = p x := by
  obtain ⟨f,hf⟩ := Hirsch.surjection G
  obtain ⟨x,hx⟩ := hf (ofAdd 1)
  obtain ⟨n,hn⟩ := h
  obtain ⟨p,⟨z,hz⟩,hp⟩ := fixed_integral (A := A) n f ⟨x,by simp [hx]⟩
    (fun w hw y => by rw [hn w hw,map_one])
  have hne : p.range ≠ ⊥ := by
    intro he
    have h' : p z ∈ p.range := ⟨z,rfl⟩
    rw [he,mem_bot] at h'
    exact hz h'
  have : Infinite p.range := IsCyclic.infinite_of_ne_bot hne
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic p.range)
  let e := (intEquivOfZPowersEqTop g hg).symm
  refine ⟨e.toMonoidHom.comp p.rangeRestrict, e.surjective.comp p.rangeRestrict_surjective,?_⟩
  intro i y
  exact congrArg e (Subtype.ext (hp i y))

end Katznelson.Flag
end
