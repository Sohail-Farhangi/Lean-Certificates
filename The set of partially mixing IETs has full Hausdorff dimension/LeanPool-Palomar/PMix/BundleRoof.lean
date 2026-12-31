module

public import PMix.SuspensionRealTime

/-! # Borel coding of families of suspensions, without a common lower bound -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set MeasureTheory
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : Ω → Type*} (R : ∀ u, RoofMap (X u)) (e : ∀ u, X u → E)

def Coded (e : ∀ u, X u → E) (x : ∀ u, X u) := Measurable (fun u ↦ e u (x u))

structure Field : Prop where
  step : ∀ x : ∀ u, X u, Coded e x → Coded e (fun u ↦ (R u).base (x u))
  back : ∀ x : ∀ u, X u, Coded e x → Coded e (fun u ↦ (R u).base.symm (x u))
  ht : ∀ x : ∀ u, X u, Coded e x → Measurable (fun u ↦ (R u).roof (x u))

def liftCode (u : Ω) (p : X u × ℝ) := (e u p.1,p.2)

namespace Field
variable {R e} (H : Field R e)
include H

variable (p : ∀ u, X u × ℝ)

theorem crossing (hp : Coded (liftCode e) p) (m : ℤ) :
    Coded (liftCode e) (fun u ↦ ((R u).deck ^ m) (p u)) := by
  induction m using intSteps with
  | zero => simpa only [zpow_zero,Equiv.Perm.one_apply] using hp
  | succ m ih =>
    simp only [deck_succ]
    let x u := (((R u).deck ^ m) (p u)).1
    have hm : Coded e x := Measurable.fst ih
    exact Measurable.prodMk (H.step x hm) ((Measurable.snd ih).sub (H.ht x hm))
  | pred m ih =>
    simp only [deck_sub]
    let x u := (((R u).deck ^ m) (p u)).1
    have hm : Coded e x := Measurable.fst ih
    have hh := H.back x hm
    exact Measurable.prodMk hh ((Measurable.snd ih).add (H.ht _ hh))

theorem index (hp : Coded (liftCode e) p) :
    Measurable (fun u ↦ (R u).exponent (p u)) := by
  refine measurable_to_countable' fun m ↦ ?_
  have he : (fun u ↦ (R u).exponent (p u)) ⁻¹' {m} =
      {u | ((R u).deck ^ m) (p u) ∈ (R u).strip} := by
    ext u
    exact ⟨fun h ↦ (show (R u).exponent (p u) = m from h) ▸ (R u).exp_spec (p u),
      fun h ↦ (R u).exp_eq _ h⟩
  rw [he]
  have hm := H.crossing p hp m
  have hx : Coded e (fun u ↦ (((R u).deck ^ m) (p u)).1) := Measurable.fst hm
  exact (measurableSet_le measurable_const (Measurable.snd hm)).inter
    (measurableSet_lt (Measurable.snd hm) (H.ht _ hx))

theorem projection (hp : Coded (liftCode e) p) :
    Coded (liftCode e) (fun u ↦ ((R u).project (p u)).val) := by
  have hh : Measurable (fun z : Ω × ℤ ↦ liftCode e z.1
      (((R z.1).deck ^ z.2) (p z.1))) :=
    measurable_from_prod_countable_left fun m ↦ H.crossing p hp m
  exact hh.comp (measurable_id.prodMk (H.index p hp))

theorem motion (p : ∀ u, (R u).Phase)
    (hp : Coded (liftCode e) (fun u ↦ (p u).val))
    {t : Ω → ℝ} (ht : Measurable t) :
    Coded (liftCode e) (fun u ↦ ((R u).move (t u) (p u)).val) :=
  H.projection (fun u ↦ translate (t u) (p u).val)
    (Measurable.prodMk (Measurable.fst hp) ((Measurable.snd hp).add ht))

end Field
end PMix.RoofMap
