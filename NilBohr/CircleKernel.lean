module

public import NilBohr.PolynomialGroup

/-!
# One circle stage from a character of a subgroup

A closed subgroup of the polynomial group contains all integer-valued
polynomials and is invariant under the shift. Cutting it by the kernel of a
shift-invariant circle character gives one stage of a circle tower. A
continuous lift from the real line suffices to prove continuity of the
circle action, without choosing a continuous section of the circle itself.
-/

@[expose] public section
noncomputable section
namespace NilBohr.PolyGroup

open PolynomialRounding Topology Alweiss

variable {n : ℕ} {a : Fin n → ℕ} {h : Monotone a}

structure Level {a : Fin n → ℕ} (h : Monotone a) where
  H : Subgroup (G h)
  closed : IsClosed (H : Set (G h))
  stable : ∀ A : G h, shift A ∈ H ↔ A ∈ H
  lattice : ∀ A : G h, IntegerValued A.mat → A ∈ H

namespace Level

variable (L : Level h)

abbrev Space := G h ⧸ L.H

theorem compact : CompactSpace L.Space := compact_quot L.H L.lattice

theorem hausdorff : T2Space L.Space := by
  apply (t2Space_iff_of_isOpenQuotientMap (QuotientGroup.isOpenQuotientMap_mk
    (G := G h) (N := L.H))).mpr
  simp only [QuotientGroup.eq]
  exact L.closed.preimage (continuous_fst.inv.mul continuous_snd)

theorem shift_eq (A B : G h) :
    (shift A : L.Space) = (shift B : L.Space) ↔ (A : L.Space) = (B : L.Space) := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← L.stable (A⁻¹ * B), shift_mul]
  have h1 : shift (1 : G h) = 1 := val_ext fun t => by
    change val (move 1 _) _ = _
    simp
  have hint : shift A⁻¹ = (shift A)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← shift_mul, inv_mul_cancel, h1]
  rw [hint]

/-- The shift descends to a homeomorphism of the coset space. -/
def action : L.Space ≃ₜ L.Space where
  toFun x := Quotient.liftOn' x (fun A : G h => (shift A : L.Space)) fun A B e =>
    (L.shift_eq A B).mpr (Quotient.sound' e)
  invFun x := Quotient.liftOn' x (fun A : G h => (shift.symm A : L.Space)) fun A B e =>
    (L.shift_eq _ _).mp (by simpa only [Homeomorph.apply_symm_apply] using
      (show (A : L.Space) = (B : L.Space) from Quotient.sound' e))
  left_inv := by
    intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg QuotientGroup.mk (shift.symm_apply_apply A)
  right_inv := by
    intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg QuotientGroup.mk (shift.apply_symm_apply A)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk L.H).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp shift.continuous)
  continuous_invFun := (QuotientGroup.isQuotientMap_mk L.H).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp shift.symm.continuous)

theorem action_mk (A : G h) : L.action (A : L.Space) = (shift A : L.Space) := rfl

theorem action_iterate (A : G h) (d : ℕ) :
    L.action^[d] (A : L.Space) = ((shift^[d] A) : L.Space) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', action_mk]

structure Character where
  φ : G h → UnitAddCircle
  cont : Continuous φ
  mul : ∀ A B, A ∈ L.H → B ∈ L.H → φ (A * B) = φ A + φ B
  fixed : ∀ A, A ∈ L.H → φ (shift A) = φ A
  zero : ∀ A : G h, IntegerValued A.mat → φ A = 0
  lift : ℝ → G h
  lift_cont : Continuous lift
  lift_mem : ∀ r, lift r ∈ L.H
  lift_val : ∀ r, φ (lift r) = (r : UnitAddCircle)

namespace Character

variable {L} (P : L.Character)

theorem one : P.φ 1 = 0 := P.zero _ integerValued_one

theorem inv (A : G h) (ha : A ∈ L.H) : P.φ A⁻¹ = -P.φ A := by
  apply eq_neg_of_add_eq_zero_left
  rw [← P.mul _ _ (L.H.inv_mem ha) ha, inv_mul_cancel, P.one]

def next : Level h where
  H := {
    carrier := {A | A ∈ L.H ∧ P.φ A = 0}
    one_mem' := ⟨L.H.one_mem, P.one⟩
    mul_mem' := by
      rintro A B ⟨ha, ea⟩ ⟨hb, eb⟩
      exact ⟨L.H.mul_mem ha hb, by rw [P.mul _ _ ha hb, ea, eb, add_zero]⟩
    inv_mem' := by
      rintro A ⟨ha, ea⟩
      exact ⟨L.H.inv_mem ha, by rw [P.inv _ ha, ea, neg_zero]⟩
  }
  closed := L.closed.inter (isClosed_eq P.cont continuous_const)
  stable := by
    intro A
    constructor
    · rintro ⟨ha, ea⟩
      have h := (L.stable A).mp ha
      exact ⟨h, (P.fixed _ h).symm.trans ea⟩
    · rintro ⟨ha, ea⟩
      exact ⟨(L.stable A).mpr ha, (P.fixed _ ha).trans ea⟩
  lattice := fun A ha => ⟨L.lattice A ha, P.zero A ha⟩

theorem eq_iff (A B : G h) : (A : P.next.Space) = (B : P.next.Space) ↔
    A⁻¹ * B ∈ L.H ∧ P.φ (A⁻¹ * B) = 0 := QuotientGroup.eq

/-- Equality in the smaller coset quotient is measured by one circle
coordinate on the fibers over the preceding quotient. -/
theorem compare (A B U V : G h) (hab : A⁻¹ * B ∈ L.H)
    (hu : U ∈ L.H) (hv : V ∈ L.H) :
    (A * U : P.next.Space) = (B * V : P.next.Space) ↔
      P.φ U = P.φ (A⁻¹ * B) + P.φ V := by
  rw [P.eq_iff, show (A * U)⁻¹ * (B * V) = U⁻¹ * ((A⁻¹ * B) * V) by group]
  rw [and_iff_right (L.H.mul_mem (L.H.inv_mem hu) (L.H.mul_mem hab hv)),
    P.mul _ _ (L.H.inv_mem hu) (L.H.mul_mem hab hv), P.mul _ _ hab hv,
    P.inv _ hu, neg_add_eq_zero]

/-- Define the right action by choosing representatives in both quotients. -/
def rotate (r : UnitAddCircle) (x : P.next.Space) : P.next.Space :=
  ((x.out * P.lift r.out : G h) : P.next.Space)

theorem rotate_mk (r : ℝ) (A : G h) :
    P.rotate (r : UnitAddCircle) (A : P.next.Space) = ((A * P.lift r : G h) : P.next.Space) := by
  have hi := (P.eq_iff _ A).mp (QuotientGroup.out_eq' (A : P.next.Space))
  exact (P.compare _ _ _ _ hi.1 (P.lift_mem _) (P.lift_mem r)).mpr (by
    rw [P.lift_val, P.lift_val, hi.2, zero_add]
    exact QuotientAddGroup.out_eq' (r : UnitAddCircle))

theorem continuous_rotate : Continuous (Function.uncurry P.rotate) := by
  have hx : IsOpenQuotientMap (fun r : ℝ => (r : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hy : IsOpenQuotientMap (fun A : G h => (A : P.next.Space)) :=
    QuotientGroup.isOpenQuotientMap_mk
  apply (hx.prodMap hy).continuous_comp_iff.mp
  have he : Function.uncurry P.rotate ∘ Prod.map (fun r : ℝ => (r : UnitAddCircle))
      (fun A : G h => (A : P.next.Space)) =
      fun z : ℝ × G h => ((z.2 * P.lift z.1 : G h) : P.next.Space) :=
    funext fun z => P.rotate_mk z.1 z.2
  rw [he]
  exact QuotientGroup.continuous_mk.comp (continuous_snd.mul (P.lift_cont.comp continuous_fst))

theorem step : CircleStep P.next.Space L.Space P.next.action L.action := by
  let p : P.next.Space → L.Space := fun x => Quotient.liftOn' x (fun A : G h => (A : L.Space))
    fun A B e => QuotientGroup.eq.mpr ((P.eq_iff A B).mp (Quotient.sound' e)).1
  have hp : Continuous p := (QuotientGroup.isQuotientMap_mk P.next.H).continuous_iff.mpr
    QuotientGroup.continuous_mk
  have idc (A : G h) : A⁻¹ * A ∈ L.H := by rw [inv_mul_cancel]; exact L.H.one_mem
  refine ⟨p, P.rotate, hp, ?_, P.continuous_rotate, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  · intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← AddCircle.coe_zero, P.rotate_mk]
    exact ((P.compare A A _ _ (idc A) (P.lift_mem 0) L.H.one_mem).mpr (by
      rw [P.lift_val, inv_mul_cancel, P.one, zero_add]; rfl)).trans
        (congrArg QuotientGroup.mk (mul_one A))
  · intro a b x
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← AddCircle.coe_add, P.rotate_mk, P.rotate_mk, P.rotate_mk, mul_assoc]
    apply (P.compare A A _ _ (idc A) (P.lift_mem _) (L.H.mul_mem (P.lift_mem _) (P.lift_mem _))).mpr
    rw [P.mul _ _ (P.lift_mem _) (P.lift_mem _), inv_mul_cancel, P.one, zero_add,
      P.lift_val, P.lift_val, P.lift_val, AddCircle.coe_add, add_comm]
  · intro a x
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rw [action_mk, P.rotate_mk, P.rotate_mk, action_mk, shift_mul]
    apply (P.compare _ _ _ _ (idc _) (P.lift_mem _) ((L.stable _).mpr (P.lift_mem _))).mpr
    rw [inv_mul_cancel, P.one, zero_add, P.fixed _ (P.lift_mem _)]
  · intro x y
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective y
    intro e
    have hab : A⁻¹ * B ∈ L.H := QuotientGroup.eq.mp e
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (P.φ (A⁻¹ * B))
    refine ⟨(r : UnitAddCircle), ?_⟩
    rw [P.rotate_mk]
    exact ((P.compare A B _ _ hab (P.lift_mem _) L.H.one_mem).mpr (by
      rw [P.lift_val, P.one, add_zero]; exact hr)).trans (congrArg QuotientGroup.mk (mul_one B))

end Character
end Level
end NilBohr.PolyGroup
