module
public import Katznelson.Extra

/-! Equivariant induction over the complex dimension. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere
open UnitVector Spin
variable {d m k l s : ℕ}

theorem extend_time (x y : Extra d) (h : extend x = extend y) : x.1 = y.1 := by
  have he := congrArg (fun v : CS (d+1) => ‖v.val 0‖^2) h
  simp only [extend_zero,ray_norm,Real.sq_sqrt x.1.property.1,
    Real.sq_sqrt y.1.property.1] at he
  exact Subtype.ext he

theorem extend_phase (x y : Extra d) (h : extend x = extend y) (ht : x.1 ≠ 0) :
    x.2.1 = y.2.1 := by
  have he := congrArg (fun v : CS (d+1) => v.val 0) h
  simp only [extend_zero,← extend_time x y h] at he
  exact ray_inj (lt_of_le_of_ne x.1.property.1 (fun hh => ht (Subtype.ext hh.symm))) he

theorem extend_tail (x y : Extra d) (h : extend x = extend y) (ht : x.1 ≠ 1) :
    x.2.2 = y.2.2 := by
  apply Subtype.ext
  funext i
  have he := congrArg (fun v : CS (d+1) => v.val i.succ) h
  simp only [extend_succ,← extend_time x y h] at he
  have hp : 0 < 1 - x.1.val :=
    sub_pos.mpr (lt_of_le_of_ne x.1.property.2 (fun hh => ht (Subtype.ext hh)))
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne') he

def merge (B : Bridge s l) (k : ℕ) (f : CS d → Spin) (x : Extra d) :=
  B.g x.1 (k • x.2.1) (f x.2.2)

theorem merge_seam (B : Bridge s l) (k : ℕ) (f : CS d → Spin)
    (x y : Extra d) (h : extend x = extend y) : merge B k f x = merge B k f y := by
  unfold merge
  rw [← extend_time x y h]
  by_cases ht : x.1 = 1
  · rw [extend_phase x y h (by rw [ht]; exact one_ne_zero),ht]
    exact B.finish _ _ _
  rw [extend_tail x y h ht]
  by_cases ht' : x.1 = 0
  · rw [ht']
    exact B.start _ _ _
  rw [extend_phase x y h ht']

structure Cyclic (d s k : ℕ) where
  f : CS d → Spin
  cont : Continuous f
  equiv : ∀ a : Torus, s • a = 0 → ∀ z, f (turn a z) = rot (k • a) * f z

theorem grow (hd : 0 < d) (B : Bridge s l) (F : Cyclic d (s*k) k) :
    Nonempty (Cyclic (d+1) (s*k) (l*k)) := by
  have hc : Continuous (merge B k F.f) := B.cont.comp (continuous_fst.prodMk
    ((continuous_snd.fst.nsmul k).prodMk (F.cont.comp continuous_snd.snd)))
  obtain ⟨g,hg,he⟩ := compact_descent (extend_cont d) (extend_surj hd) hc (merge_seam B k F.f)
  refine ⟨⟨g,hg,fun a ha z => ?_⟩⟩
  obtain ⟨x,rfl⟩ := extend_surj hd z
  rw [← extend_turn,he,he]
  simp only [merge,turnExtra,smul_add,F.equiv a ha,mul_smul]
  exact B.equiv _ (by rw [← mul_smul,ha]) _ _ _

end Katznelson.Sphere
end
