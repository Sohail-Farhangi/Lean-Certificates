module
public import Revision.UPLevel

/-! Integer row automorphisms, triangular flags and composition modulo an arbitrary modulus. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Congruences
variable {A : Register}
abbrev Auto (A : Register) := A.Row ≃+ A.Row

def Tri (f : Auto A) := ∀ k r, A.Below (k+1) r → A.Below k (f r-r)

def Fixed (f : Auto A) (k : ℕ) := ∀ r, A.Below k r → f r = r

def Same (f : Auto A) (n : ℕ) := ∀ r, ∃ v : A.Row, f r = r + n • v

def triad (f g h : Auto A) := (f.trans g.symm).trans h

def Torsor (P : Auto A → Prop) :=
  ∀ f g h, P f → P g → P h → P (triad f g h)

def Approx (P : Auto A → Prop) := ∀ n : ℕ, 0 < n → ∃ f, P f ∧ Same f n

variable {f g h : Auto A}

theorem Same.inv {n : ℕ} (hs : Same f n) : Same f.symm n := by
  intro r
  obtain ⟨v,hv⟩ := hs (f.symm r)
  rw [f.apply_symm_apply] at hv
  exact ⟨-v,by rw [smul_neg,← sub_eq_add_neg]; exact eq_sub_iff_add_eq.mpr hv.symm⟩

theorem Same.trans {n : ℕ} (hf : Same f n) (hg : Same g n) : Same (f.trans g) n := by
  intro r
  obtain ⟨v,hv⟩ := hf r
  obtain ⟨w,hw⟩ := hg (f r)
  exact ⟨v+w,by rw [AddEquiv.trans_apply,hw,hv,add_assoc,smul_add]⟩

theorem Same.weaken {n m : ℕ} (hs : Same f (n*m)) : Same f n := by
  intro r
  obtain ⟨v,hv⟩ := hs r
  exact ⟨m • v,by rw [hv,mul_smul]⟩

theorem Same.coord {n m : ℕ} (hs : Same f (n*m)) (r : A.Row) (i j : A.I) :
    (m:ℤ) ∣ f r i j - r i j := by
  obtain ⟨v,hv⟩ := hs r
  refine ⟨n*v i j,?_⟩
  rw [hv]
  change r i j + (n*m) • v i j - r i j = _
  rw [nsmul_eq_mul,Nat.cast_mul]
  ring

theorem Tri.keep (ht : Tri f) (k : ℕ) {r : A.Row} (hr : A.Below k r) :
    A.Below k (f r) := by
  intro i j hi
  have h := ht k r (PET.weaker hr (Nat.le_succ _)) i j hi
  exact (sub_eq_zero.mp h).trans (hr i j hi)

theorem Tri.keep_inv (ht : Tri f) (k : ℕ) {r : A.Row} (hr : A.Below k r) :
    A.Below k (f.symm r) := by
  induction k generalizing r with
  | zero =>
    have he : r = 0 := funext fun i => funext fun j => hr i j (Nat.zero_le _)
    rw [he,map_zero]
    exact fun _ _ _ => rfl
  | succ k ih =>
    have hh := ih (ht k r hr)
    rw [map_sub,f.symm_apply_apply] at hh
    have he := PET.minus hr (PET.weaker hh (Nat.le_succ _))
    rwa [sub_sub_cancel] at he

theorem Tri.inv (ht : Tri f) : Tri f.symm := by
  intro k r hr
  have hh := ht.keep_inv (k+1) hr
  have hu := ht k _ hh
  rw [f.apply_symm_apply] at hu
  intro i j hi
  exact sub_eq_zero.mpr (sub_eq_zero.mp (hu i j hi)).symm

theorem Tri.trans (ht : Tri f) (hu : Tri g) : Tri (f.trans g) := by
  intro k r hr i j hi
  exact sub_eq_zero.mpr ((sub_eq_zero.mp (hu k _ (ht.keep _ hr) i j hi)).trans
    (sub_eq_zero.mp (ht k r hr i j hi)))

theorem Same.torsor (A : Register) (n : ℕ) : Torsor (A:=A) (fun f => Same f n) :=
  fun _ _ _ hf hg hh => (hf.trans hg.inv).trans hh

theorem Tri.torsor (A : Register) : Torsor (A:=A) Tri :=
  fun _ _ _ hf hg hh => (hf.trans hg.inv).trans hh


end Congruences

end RegisterAction

end Katznelson.Lifting
end
