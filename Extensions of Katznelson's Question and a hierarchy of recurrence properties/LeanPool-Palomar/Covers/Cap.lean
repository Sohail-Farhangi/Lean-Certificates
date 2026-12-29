module
public import Covers.Feed

/-! Packing two overlapping address copies into a normalized local signal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

def cap (x : ℍ) := (max 1 ‖x‖)⁻¹ • x
def rem (x : ℍ) := Real.sqrt (1-‖cap x‖^2)

theorem cap_cont : Continuous cap :=
  ((continuous_const.max continuous_id.norm).inv₀ (fun _ => (lt_of_lt_of_le zero_lt_one
    (le_max_left _ _)).ne')).smul continuous_id

theorem cap_norm (x : ℍ) : ‖cap x‖ = ‖x‖ / max 1 ‖x‖ := by
  rw [cap,norm_smul,norm_inv,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

def pack (x : ℍ) : Bud := ⟨(cap x,rem x),by
  have h : ‖cap x‖ ≤ 1 := by
    rw [cap_norm,div_le_iff₀ (by positivity),one_mul]
    exact le_max_right _ _
  refine ⟨?_,Real.sqrt_nonneg _⟩
  change ‖cap x‖^2 + rem x^2 = 1
  rw [rem,Real.sq_sqrt (by nlinarith [norm_nonneg (cap x)])]; ring⟩

theorem pack_cont : Continuous pack :=
  (cap_cont.prodMk ((continuous_const.sub (cap_cont.norm.pow 2)).sqrt)).subtype_mk _

theorem pack_full (x : ℍ) (h : 1 ≤ ‖x‖) : (pack x).tail = 0 := by
  change Real.sqrt (1-‖cap x‖^2) = 0
  rw [cap_norm,max_eq_right h,div_self (zero_lt_one.trans_le h).ne']
  norm_num

theorem pack_turn (m : Order) (a : ℤ) (x : ℍ) :
    pack (R m a x) = (pack x).act m a := by
  have h : ‖R m a x‖ = ‖x‖ := by
    unfold R; rw [norm_mul,Spin.norm,one_mul]
  apply Subtype.ext
  apply Prod.ext
  · change cap (R m a x) = R m a (cap x)
    rw [cap,cap,h,R_smul]
  · change rem (R m a x) = rem x
    rw [rem,rem,cap_norm,cap_norm,h]

abbrev Duo := Bool → ℍ

def fuse (m : Order) (f : Duo) := pack (merge m (f false) (f true))

theorem fuse_cont (m : Order) : Continuous (fuse m) :=
  pack_cont.comp (f := fun v : Duo => merge m (v false) (v true))
    ((merge_cont m).comp (f:=fun v : Duo => (v false,v true))
      ((continuous_apply false).prodMk (continuous_apply true)))

theorem fuse_full (m : Order) (f : Duo) (b : Bool) (h : ‖f b‖ = 1) : (fuse m f).tail = 0 := by
  apply pack_full
  have he := merge_sq m (f false) (f true)
  cases b <;> rw [h] at he <;>
    nlinarith [norm_nonneg (merge m (f false) (f true)),sq_nonneg ‖f false‖,sq_nonneg ‖f true‖]

theorem fuse_turn (m : Order) (a : ℤ) (f : Duo) :
    fuse m (fun b => R (up m) a (f b)) = (fuse m f).act m a := by
  rw [fuse,merge_turn,pack_turn]; rfl

end Katznelson.Iris
end
