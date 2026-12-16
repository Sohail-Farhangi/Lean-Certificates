module
public import Katznelson.Haar

/-! Lower bound on the number of points of a shifted grid in an
arc. Use a lift to the real line; count with no generic-position
restriction on the shift. -/
@[expose] public section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

variable {m : ℕ}

def arc (a b : ℝ) : Set Torus := (fun x : ℝ => (x:Torus)) '' Set.Icc a b

theorem closed_arc (a b : ℝ) : IsClosed (arc a b) :=
  (isCompact_Icc.image (show Continuous (fun x : ℝ => (x:Torus)) by
    exact continuous_quotient_mk')).isClosed

def residue (m : ℕ) [NeZero m] (q : ℤ) : Fin m := ⟨(q:ZMod m).val,ZMod.val_lt _⟩

theorem residue_eq [NeZero m] (q : ℤ) : (residue m q).val • root m = ((q/(m:ℝ):ℝ):Torus) := by
  have hu : ((q:ℤ):ZMod m) = (((residue m q).val:ℤ):ZMod m) := by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_zmod_val _).symm
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hu
  rw [← natCast_zsmul,sub_eq_iff_eq_add.mp hj,add_smul,mul_comm (m:ℤ),mul_smul,
    natCast_zsmul,root_order (NeZero.pos _),smul_zero,zero_add,root,
    ← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div]

theorem lift (t : Torus) : ∃ x : ℝ, (x:Torus) = t := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) t
  exact ⟨x,rfl⟩

theorem res_inj [NeZero m] {u v : ℕ} (q : ℤ) (hu : u < m) (hv : v < m)
    (he : residue m (q+u) = residue m (q+v)) : u = v := by
  have h : ((q+u:ℤ):ZMod m) = ((q+v:ℤ):ZMod m) :=
    ZMod.val_injective m (congrArg Fin.val he)
  push_cast at h
  have hx := congrArg ZMod.val (add_left_cancel h)
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using hx


open Classical
def landing (m : ℕ) (t : Torus) (B : Set Torus) :=
  (univ : Finset (Fin m)).filter fun l => t + l.val • root m ∈ B

theorem many (hm : 0 < m) (t : Torus) {a b w : ℝ}
    (hw : 0 ≤ w) (hw' : w < 1) (hg : a + w + 1/(m:ℝ) ≤ b) :
    (m:ℝ)*w < (landing m t (arc a b)).card := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨x,rfl⟩ := lift t
  have hm' : (0:ℝ) < m := by positivity
  let p := ⌊(m:ℝ)*w⌋₊
  let q := ⌈(a-x)*m⌉
  have hp : p < m :=
    (Nat.floor_lt (by positivity : (0:ℝ) ≤ m*w)).mpr (mul_lt_of_lt_one_right hm' hw')
  have hl : (a-x)*m ≤ (q:ℝ) := Int.le_ceil _
  have hu : (q:ℝ) < (a-x)*m + 1 := Int.ceil_lt_add_one _
  have hi : p+1 ≤ (landing m (x:Torus) (arc a b)).card := by
    rw [← card_range (p+1)]
    apply card_le_card_of_injOn (fun j : ℕ => residue m (q+j))
    · intro j hj
      have hj' : j ≤ p := Nat.le_of_lt_succ (mem_range.mp hj)
      have ht := (Nat.cast_le.mpr hj' : (j:ℝ) ≤ p).trans
        (Nat.floor_le (by positivity : 0 ≤ (m:ℝ)*w))
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [residue_eq,← AddCircle.coe_add]
      refine Set.mem_image_of_mem _ ⟨?_,?_⟩
      · rw [← sub_le_iff_le_add',le_div_iff₀ hm',Int.cast_add,Int.cast_natCast]
        linarith
      apply le_trans _ hg
      rw [← le_sub_iff_add_le',div_le_iff₀ hm',Int.cast_add,Int.cast_natCast]
      have := div_mul_cancel₀ (1:ℝ) hm'.ne'
      linarith
    intro u hu v hv he
    exact res_inj q ((Nat.le_of_lt_succ (mem_range.mp hu)).trans_lt hp)
      ((Nat.le_of_lt_succ (mem_range.mp hv)).trans_lt hp) he
  exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hi)

end Katznelson.Spacer
end
