module
public import Witness.Near

/-! Products and real linear combinations of the branches of a generalized polynomial. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset

def Affine (p : Phase) : Prop := ∃ b : ℝ, ∃ f, Centered f ∧ p = fun n => b + f n

structure LinearClass (C : Phase → Prop) : Prop where
  zero : C (fun _ => 0)
  add : ∀ {p q}, C p → C q → C (fun n => p n + q n)
  scale : ∀ (a : ℝ) {p}, C p → C (fun n => a * p n)

theorem centered_linear : LinearClass Centered := ⟨.zero, .add, .scale⟩

theorem Centered.affine {p} (hp : Centered p) : Affine p :=
  ⟨0,p,hp, by simp⟩

theorem affine_const (c : ℝ) : Affine (fun _ => c) :=
  ⟨c, _, .zero, by simp⟩

theorem affine_linear : LinearClass Affine where
  zero := affine_const _
  add := by
    rintro _ _ ⟨b,p,hp,rfl⟩ ⟨c,q,hq,rfl⟩
    exact ⟨b+c, _, hp.add hq, by funext; ring⟩
  scale := by
    rintro a _ ⟨b,p,hp,rfl⟩
    exact ⟨a*b, _, hp.scale a, by funext; ring⟩

theorem centered_right_mul {p q} (hp : Centered p) (hq : Affine q) :
    Centered (fun n => p n * q n) := by
  obtain ⟨b,q,hq,rfl⟩ := hq
  convert (hp.scale b).add (hp.mul hq) using 1
  funext; ring

theorem affine_mul {p q} (hp : Affine p) (hq : Affine q) :
    Affine (fun n => p n * q n) := by
  obtain ⟨a,p,hp,rfl⟩ := hp
  convert affine_linear.add (affine_linear.scale a hq) (centered_right_mul hp hq).affine using 1
  funext; ring

namespace LinearClass
variable {C : Phase → Prop} (L : LinearClass C) {p q : Phase}
include L
theorem fits_add (hp : Fits C p) (hq : Fits C q) : Fits C (fun n => p n + q n) :=
  hp.pair hq (· + ·) (fun _ _ => L.add)

theorem fits_scale (a : ℝ) (hp : Fits C p) : Fits C (fun n => a * p n) :=
  hp.bind (a * ·) fun _ h => Fits.one (L.scale a h)

theorem fits_neg (hp : Fits C p) : Fits C (fun n => -p n) := by
  simpa using L.fits_scale (-1) hp

theorem fits_lin {k : ℕ} (a : Fin k → ℝ) (f : Fin k → Time)
    (h : ∀ i, Fits C (fun n => f i n)) : Fits C (lin a f) := by
  unfold lin
  generalize (univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simpa using Fits.one L.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact L.fits_add (L.fits_scale (a i) (h i)) ih

end LinearClass
end Witness
