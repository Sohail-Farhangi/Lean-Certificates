module

public import IET.LocalGaugeLaw

/-! # Block triangular transition matrices between fixed lattice coordinates -/

@[expose] public section
noncomputable section
namespace IET.Clock

open IET.Boundary IET.Hierarchy IET.QuotientLine Filter MeasureTheory Set Mixing

variable {G Δ : Type*} [AddCommGroup G] [AddCommGroup Δ]

theorem descend_equiv (q p : G →+ Δ) (hq : Function.Surjective q)
    (hp : Function.Surjective p) (h : ∀ a, q a = 0 ↔ p a = 0) :
    ∃ D : Δ ≃+ Δ, ∀ a, D (q a) = p a := by
  choose i hi using fun a => hq a
  let F (v : Δ) := p (i v)
  have he (a : G) : F (q a) = p a := by
    unfold F
    rw [← sub_eq_zero,← map_sub,← h,map_sub, hi,sub_self]
  have hm : ∀ v w, F (v+w) = F v + F w := by
    intro v w
    obtain ⟨a,rfl⟩ := hq v
    obtain ⟨b,rfl⟩ := hq w
    rw [← map_add,he,he,he,map_add]
  have hb : Function.Bijective F := by
    constructor
    · intro v w
      obtain ⟨a,rfl⟩ := hq v
      obtain ⟨b,rfl⟩ := hq w
      rw [he,he,← sub_eq_zero,← map_sub,← h,map_sub,sub_eq_zero]
      exact id
    intro v
    obtain ⟨a,rfl⟩ := hp v
    exact ⟨q a,he a⟩
  exact ⟨⟨Equiv.ofBijective F hb,hm⟩,he⟩

variable {k c t : ℕ} {e : Lattice k ≃+ Lattice c × Lattice t}

structure Block (e : Lattice k ≃+ Lattice c × Lattice t) where
  full : Lattice k ≃+ Lattice k
  time : Lattice t ≃+ Lattice t
  triangular : ∀ a, snd e (full a) = time (snd e a)

namespace Block

def identity (e : Lattice k ≃+ Lattice c × Lattice t) : Block e :=
  ⟨AddEquiv.refl _,AddEquiv.refl _,fun _ => rfl⟩

def inv (M : Block e) : Block e :=
  ⟨M.full.symm,M.time.symm,fun v => M.time.injective (by
    rw [← M.triangular, M.time.apply_symm_apply, M.full.apply_symm_apply])⟩

variable (M : Block e)

def twist : Phase (Lattice c) →ₜ* Phase (Lattice c) := twistMap e e M.full
def bias : Phase (Lattice c) →ₜ* Phase (Lattice t) := offset e e M.full

def act (z : Phase (Lattice c)) (χ : Phase (Lattice t)) :=
  phaseMap M.time (M.bias z) χ

theorem act_continuous : Continuous (fun p : Phase (Lattice c) × Phase (Lattice t) =>
    M.act p.1 p.2) :=
  (M.bias.continuous.comp continuous_fst).mul
    ((pull M.time.toAddMonoidHom).continuous.comp continuous_snd)

theorem preserving (z : Phase (Lattice c)) :
    MeasurePreserving (M.act z) (uniform (Lattice t)) (uniform (Lattice t)) :=
  affine_preserving _ _

theorem phases (z : Phase (Lattice c)) (χ : Phase (Lattice t)) :
    assemble e (M.twist z,M.act z χ) = pull M.full.toAddMonoidHom (assemble e (z,χ)) := by
  rw [← assemble_read e (pull M.full.toAddMonoidHom _),
    read_transport e e M.full M.time M.triangular]
  rfl

theorem undo (z : Phase (Lattice c)) (χ : Phase (Lattice t)) :
    (M.inv.twist (M.twist z), M.inv.act (M.twist z) (M.act z χ)) = (z,χ) := by
  have hinj : Function.Injective (assemble e) :=
    Function.LeftInverse.injective (f := assemble e) (g := readPhase e) (read_assemble e)
  apply hinj
  rw [M.inv.phases,M.phases]
  exact (pullEquiv M.full).symm_apply_apply _

def twistEquiv : Phase (Lattice c) ≃ᵐ Phase (Lattice c) where
  toFun := M.twist
  invFun := M.inv.twist
  measurable_toFun := M.twist.continuous.measurable
  measurable_invFun := M.inv.twist.continuous.measurable
  left_inv z := congrArg Prod.fst (M.undo z 1)
  right_inv z := congrArg Prod.fst (M.inv.undo z 1)

end Block

namespace Gauge

variable (E : Gauge G k c t)

def Arrow (D : G ≃+ G) (M : Block E.e) : Prop := ∀ a, M.full (E.q a) = E.q (D a)

noncomputable def transition (D : G ≃+ G) : Block E.e := by
  classical
  exact if h : ∃ M, E.Arrow D M then h.choose else Block.identity _

theorem transition_spec (D : G ≃+ G)
    (h : ∀ a, E.q a = 0 ↔ E.q (D a) = 0)
    (ht : ∀ a, E.time a = 0 ↔ E.time (D a) = 0) :
    E.Arrow D (E.transition D) := by
  have ht' : Function.Surjective E.time :=
    fun v => ⟨_,E.time_section v⟩
  obtain ⟨U,hU⟩ := descend_equiv E.q (E.q.comp D.toAddMonoidHom)
    E.surjective (E.surjective.comp D.surjective) h
  obtain ⟨V,hV⟩ := descend_equiv E.time (E.time.comp D.toAddMonoidHom)
    ht' (ht'.comp D.surjective) ht
  have hu (a : Lattice k) : snd E.e (U a) = V (snd E.e a) := by
    obtain ⟨v,rfl⟩ := E.surjective a
    rw [hU]
    exact (hV v).symm
  have hex : ∃ M, E.Arrow D M := ⟨⟨U,V,hu⟩,hU⟩
  rw [transition,dite_eq_left hex]
  exact hex.choose_spec

end Gauge

end IET.Clock
end
