module

public import IET.SplitTrace
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.AdjointAction.JordanChevalley
public import Mathlib.Algebra.Lie.Quotient

/-!
# Reductivity and the central action

Let L be a matrix Lie algebra whose associative envelope has nondegenerate
trace. Its centre acts semisimply, and its quotient by the centre has no
nonzero solvable ideals. The latter assertion also holds for every
homomorphic image in which the centre acts by zero.
-/

@[expose] public section
noncomputable section
namespace IET.Split

open Module LinearMap LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

theorem surjective_trivial {M N : Type*} [LieRing M] [LieAlgebra K M]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K M] [HasTrivialRadical K M]
    (f : M →ₗ⁅K⁆ N) (hf : Function.Surjective f) :
    HasTrivialRadical K N := by
  rw [hasTrivialRadical_iff_no_abelian_ideals]
  intro I hi
  rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, LieSubmodule.lie_eq_bot_iff] at hi
  let J := I.comap f ⊓ f.ker.killingCompl
  have he : IsLieAbelian J := by
    rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, LieSubmodule.lie_eq_bot_iff]
    rintro x ⟨hx,hx'⟩ y ⟨hy,-⟩
    have hk : ⁅x,y⁆ ∈ f.ker := by rw [LieHom.mem_ker, f.map_lie]; exact hi _ hx _ hy
    have hm : ⁅x,y⁆ ∈ (f.ker ⊓ f.ker.killingCompl : LieIdeal K M) :=
      ⟨hk,lie_mem_left _ _ _ _ _ hx'⟩
    rw [f.ker.isCompl_killingCompl.inf_eq_bot] at hm
    exact hm
  have hj := (hasTrivialRadical_iff_no_abelian_ideals K M).mp inferInstance J he
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x,rfl⟩ := hf y
  have hmem : x ∈ (f.ker ⊔ f.ker.killingCompl : LieIdeal K M) := by
    rw [f.ker.isCompl_killingCompl.sup_eq_top]; exact LieSubmodule.mem_top _
  obtain ⟨a,ha,b,hb,rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hmem
  rw [map_add,LieHom.mem_ker.mp ha,zero_add] at hy ⊢
  have hb' : b ∈ J := ⟨hy,hb⟩
  rw [hj,LieSubmodule.mem_bot] at hb'
  rw [hb',map_zero]
  exact zero_mem _

variable {L : LieSubalgebra K (End K E)}

omit [CharZero K] [FiniteDimensional K E] in
theorem comm_of_center (z : L) (hz : z ∈ center K L) :
    ∀ x ∈ L, (z : End K E) * x = x * z := by
  rw [← self_module_ker_eq_center, LieModule.mem_ker] at hz
  intro x hx
  exact sub_eq_zero.mp (congrArg Subtype.val (hz ⟨x,hx⟩))

theorem Clean.central_envelope (h : Clean (Algebra.adjoin K (L : Set (End K E))))
    (z : L) (hz : z ∈ center K L) :
    Clean (Algebra.adjoin K ({z.val} : Set (End K E))) := by
  apply h.normalized _ (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr z.property))
  intro x hx b hb
  suffices b*x = x*b by rw [this, sub_self]; exact zero_mem _
  induction hb using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact comm_of_center z hz x hx
  | algebraMap r => exact Algebra.commutes r x
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

theorem Clean.central_ss (h : Clean (Algebra.adjoin K (L : Set (End K E))))
    (z : L) (hz : z ∈ center K L) : z.val.IsSemisimple := by
  obtain ⟨n,hn,s,_,hnil,hss,e⟩ := z.val.exists_isNilpotent_isSemisimple
  have h0 : n = 0 := by
    apply h.central_envelope z hz _ hn
    intro b hb
    have hc := Algebra.commute_of_mem_adjoin_singleton_of_commute hb
      (Algebra.commute_of_mem_adjoin_self hn).symm
    exact (isNilpotent_trace_of_isNilpotent (hc.isNilpotent_mul_right hnil)).eq_zero
  rwa [e,h0,zero_add]

theorem Clean.central_bracket (h : Clean (Algebra.adjoin K (L : Set (End K E))))
    (x y : L) (hz : ⁅x,y⁆ ∈ center K L) : ⁅x,y⁆ = 0 := by
  apply Subtype.ext
  apply h.central_envelope _ hz _ (Algebra.subset_adjoin (Set.mem_singleton _))
  intro b hb
  have hby : b * y.val = y.val * b := by
    induction hb using Algebra.adjoin_induction with
    | mem z he => rw [Set.mem_singleton_iff.mp he]; exact comm_of_center _ hz _ y.property
    | algebraMap r => exact Algebra.commutes r y.val
    | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
    | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  change trace K E (⁅x.val,y.val⁆ * b) = 0
  rw [trace_lie_mul_eq, Ring.lie_def, hby, sub_self, mul_zero, map_zero]

theorem Clean.reductive (h : Clean (Algebra.adjoin K (L : Set (End K E)))) :
    HasTrivialRadical K (L ⧸ center K L) := by
  rw [hasTrivialRadical_iff_no_abelian_ideals]
  intro I hi
  rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, LieSubmodule.lie_eq_bot_iff] at hi
  let q := (center K L).mkQ
  let U : Set (End K E) := Subtype.val '' {z : L | q z ∈ I}
  have hU : U ⊆ L := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have hn : ∀ x ∈ L, ∀ y ∈ U, y*x - x*y ∈ U := by
    rintro x hx _ ⟨z,hz,rfl⟩
    refine ⟨⁅z,(⟨x,hx⟩ : L)⁆,?_,rfl⟩
    change q _ ∈ I
    rw [q.map_lie]
    exact lie_mem_left _ _ _ _ _ hz
  have hc : ∀ y ∈ U, ∀ z ∈ U, y*z = z*y := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    have he : ⁅y,z⁆ ∈ center K L := by
      rw [← LieIdeal.mkQ_eq_zero, LieHom.map_lie]
      exact hi _ hy _ hz
    exact sub_eq_zero.mp (congrArg Subtype.val (h.central_bracket y z he))
  apply eq_bot_iff.mpr
  intro a ha
  obtain ⟨z,rfl⟩ := (center K L).surjective_mkQ a
  rw [LieSubmodule.mem_bot,LieIdeal.mkQ_eq_zero,← self_module_ker_eq_center,LieModule.mem_ker]
  intro x
  exact Subtype.ext (h.abelian U hU hn hc _ x.property _ ⟨z,ha,rfl⟩)


theorem Clean.surjective (h : Clean (Algebra.adjoin K (L : Set (End K E))))
    {N : Type*} [LieRing N] [LieAlgebra K N] (f : L →ₗ⁅K⁆ N)
    (hf : Function.Surjective f) (hc : ∀ z ∈ center K L, f z = 0) :
    HasTrivialRadical K N := by
  have := h.reductive
  let q := (center K L).mkQ
  let g : (L ⧸ center K L) →ₗ[K] N :=
    (center K L).toSubmodule.liftQ (f : L →ₗ[K] N) (fun z hz => hc z hz)
  have hg : ∀ x, g (q x) = f x := fun _ => rfl
  let F : (L ⧸ center K L) →ₗ⁅K⁆ N := {
    __ := g
    map_lie' := by
      intro x y
      obtain ⟨a,rfl⟩ := (center K L).surjective_mkQ x
      obtain ⟨b,rfl⟩ := (center K L).surjective_mkQ y
      rw [← LieHom.map_lie]
      exact f.map_lie a b }
  apply surjective_trivial F
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨q x,hg x⟩

end IET.Split
end
