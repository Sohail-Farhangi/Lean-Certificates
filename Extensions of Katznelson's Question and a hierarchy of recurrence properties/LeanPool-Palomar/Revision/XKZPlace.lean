module
public import Revision.XKZSmall
public import Revision.XKZScales

/-! Integer addresses for the Hamming graph. A difference of two addresses
acts by the corresponding difference of words away from the guards. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hamming
variable {m : ℕ} {p B : ℤ}

def letters (a : Word m 2) (i : ℕ) : ℤ := if h : i < m then (a ⟨i,h⟩).val else 0

theorem binary (a : Word m 2) (i : ℕ) : 0 ≤ letters a i ∧ letters a i ≤ 1 := by
  unfold letters
  split
  · rename_i h
    have := (a ⟨i,h⟩).val_lt
    omega
  · omega

def addr (p B : ℤ) (a : Word m 2) := low p B (letters a) m

theorem expand (p B : ℤ) (a : Word m 2) (i : Fin m) : ∃ k : ℤ,
    addr p B a = low p B (letters a) i.val + letters a i.val * (B*scale p B i.val) +
      2*B*scale p B i.val*k := by
  obtain ⟨k,hk⟩ := high (p:=p) (B:=B) (letters a) i.isLt
  rw [next,low,low,sum_range_succ] at hk
  exact ⟨k,sub_eq_iff_eq_add'.mp hk⟩

theorem address {L : ℕ} {x : ℤ} (hp : 0 < p) (hb : 0 < B) (i : Fin m)
    (a b : Word m 2) (j : Fin L) (hs : ¬ unsafeAt B (x / scale p B i.val) j) :
    digit B (scale p B i.val) j (x + (addr p B b - addr p B a)) =
      digit B (scale p B i.val) j x + (b i - a i) := by
  let w := scale p B i.val
  have hw : 0 < w := by unfold w scale; positivity
  obtain ⟨u,hu⟩ := expand p B a i
  obtain ⟨v,hv⟩ := expand p B b i
  let r := low p B (letters b) i.val - low p B (letters a) i.val
  have hr : |r| < w := by
    have ha := bounds hp hb _ (binary a) i.val
    have hh := bounds hp hb _ (binary b) i.val
    unfold r w
    rw [abs_lt]
    omega
  rw [show x + (addr p B b - addr p B a) =
      x+r+(letters b i.val - letters a i.val)*(B*w) + 2*B*w*(v-u) by
        rw [hu,hv]; unfold r w; ring]
  rw [fixed hw hb _ _ (dvd_mul_right _ _), move hw hb, still hw hb hs hr]
  simp [letters,i.isLt,w]

end Katznelson.Correspondence.Kriz
end
