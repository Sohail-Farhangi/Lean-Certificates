module
public import Katznelson.BandModes

/-! The complete graph without its loops has exactly the multiplier -1/(q-1) off the constants. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {q : ℕ} [NeZero q]
abbrev Other (q : ℕ) := {z : ZMod q // z ≠ 0}

theorem count_others : Fintype.card (Other q) = q-1 := by
  simpa only [ZMod.card,Fintype.card_unique] using
    Fintype.card_subtype_compl (fun a : ZMod q => a = 0)

def avoidZero (z : Other q) := z.val

theorem others {ψ : Dual (ZMod q)} (hψ : ψ ≠ 0) :
    eigen (avoidZero (q:=q)) ψ = (-1:ℂ)/(q-1:ℕ) := by
  have h : ∑ x : ZMod q, ψ x = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  have he : ∑ a : Other q, ψ a.val = -1 := by
    rw [← sum_subtype (univ.erase (0:ZMod q)) (by intro x; simp) ψ]
    have hs := add_sum_erase univ ψ (mem_univ (0:ZMod q))
    rw [h,AddChar.map_zero_eq_one] at hs
    exact eq_neg_of_add_eq_zero_right hs
  rw [eigen,mean,count_others]
  exact congrArg (fun t : ℂ => t / ((q-1:ℕ):ℂ)) he

theorem other_ne (h : 2 ≤ q) : Nonempty (Other q) :=
  Fintype.card_pos_iff.mp (by rw [count_others]; omega)

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

def combine (s : I → G) (v : Other q × I) := (v.1.val,s v.2)

omit [Fintype G] in
theorem separate (ψ : Dual (ZMod q × G)) (s : I → G) :
    eigen (combine s) ψ =
      eigen avoidZero (ψ.compAddMonoidHom (AddMonoidHom.inl _ _)) *
      eigen s (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) := by
  unfold eigen
  rw [← mean_times]
  apply congrArg mean
  funext v
  change ψ (v.1.val,s v.2) = ψ (v.1.val,0)*ψ (0,s v.2)
  rw [← AddChar.map_add_eq_mul]
  simp

end Katznelson.Channels
end
