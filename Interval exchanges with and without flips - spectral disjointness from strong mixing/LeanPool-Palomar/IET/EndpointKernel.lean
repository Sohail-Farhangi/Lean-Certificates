module
public import IET.EndpointAction
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Row-monomial transformations of the zero-cochain space

Using both endpoints as redundant coordinates avoids choosing representatives
of the peripheral classes. Each output reads one input coordinate, multiplied
by a unit in the specified subgroup. It is not necessary for the coordinate
selection on the ambient, redundant coordinates to be a permutation.
-/

@[expose] public section
namespace IET.Endpoint
noncomputable section

variable {ι F : Type*} [Field F] {q : ι → Fˣ} {a b : ι}

def topValue (d : Data ι F) (i : ι × Bool) : F :=
  if i.2 then d.R i.1 else d.L i.1

def Rows (M : Subgroup Fˣ) (P : Data ι F → Prop) (T : Data ι F → Data ι F) : Prop :=
  ∀ i : ι × Bool, ∃ j : ι × Bool, ∃ c ∈ M,
    ∀ d, P d → topValue (T d) i = (c : F) * topValue d j

theorem Rows.id (M : Subgroup Fˣ) (P : Data ι F → Prop) :
    Rows M P _root_.id := by
  intro i
  exact ⟨i, 1, M.one_mem, fun d _ => (one_mul _).symm⟩

theorem Rows.comp {M : Subgroup Fˣ} {P Q : Data ι F → Prop} {T S : Data ι F → Data ι F}
    (hs : Rows M Q S) (ht : Rows M P T) (hp : ∀ d, P d → Q (T d)) : Rows M P (S ∘ T) := by
  intro i
  obtain ⟨j, c, hc, he⟩ := hs i
  obtain ⟨k, r, hr, hh⟩ := ht j
  refine ⟨k, c*r, M.mul_mem hc hr, ?_⟩
  intro d hd
  rw [Function.comp_apply, he (T d) (hp d hd), hh d hd, Units.val_mul, mul_assoc]

variable [DecidableEq ι] {M : Subgroup Fˣ}

theorem top_rows (a b : ι) (hm : q b ∈ M) :
    Rows M (fun d => cochain q d = 0) (fun d => topMove q d a b) := by
  rintro ⟨i, r⟩
  cases r with
  | false => exact ⟨(i,false), 1, M.one_mem, fun d _ => (one_mul _).symm⟩
  | true =>
    by_cases hi : i = a
    · subst i
      refine ⟨(b,false), (q b)⁻¹, M.inv_mem hm, ?_⟩
      intro d hd
      have hb : d.L b = (q b : F) * d.l b := sub_eq_zero.mp (congrFun hd b)
      simp [topValue, topMove, hb]
    · exact ⟨(i,true), 1, M.one_mem, fun d _ => by simp [topValue, topMove, hi]⟩

theorem bottom_rows (a b : ι) (hm : q b ∈ M) :
    Rows M (fun d => Fits q d ∧ cochain q d = 0 ∧ d.R a = d.r b)
      (fun d => bottomMove q d a b) := by
  have hz (d : Data ι F) (hd : Fits q d ∧ cochain q d = 0 ∧ d.R a = d.r b) :
      d.R b + (q b : F) * (d.L a - d.R a) = (q b : F) * d.L a := by
    have hh := right_cochain hd.1 b
    rw [hd.2.1, Pi.zero_apply] at hh
    rw [hd.2.2, sub_eq_zero.mp hh.symm]
    ring
  rintro ⟨i, r⟩
  cases r with
  | false =>
    by_cases ha : i = a
    · exact ⟨(a,false), q b, hm, fun d hd => by simp [topValue, bottomMove, ha, hz d hd]⟩
    · exact ⟨(i,false), 1, M.one_mem, fun d _ => by simp [topValue, bottomMove, ha]⟩
  | true =>
    by_cases ha : i = a
    · exact ⟨(b,true), 1, M.one_mem, fun d _ => by simp [topValue, bottomMove, ha]⟩
    by_cases hb : i = b
    · exact ⟨(a,false), q b, hm, fun d hd => by
        subst i
        simp [topValue, bottomMove, ha, hz d hd]⟩
    · exact ⟨(i,true), 1, M.one_mem, fun d _ => by simp [topValue, bottomMove, ha, hb]⟩

end
end IET.Endpoint
