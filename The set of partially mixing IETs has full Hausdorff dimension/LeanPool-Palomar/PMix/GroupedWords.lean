module

public import PMix.ProjectiveWords

/-! # Grouped words: a uniform exponential rate proportional to the grouping size -/
@[expose] public section
noncomputable section
open Set Metric PMix.SectionMap
open scoped ENNReal
namespace PMix.Tree.Branches

variable {I J : Type*} {k : ℕ} {S : Branches I (Fin k → ℝ)}
    {T : Branches J (Fin k → ℝ)}
    {A : I → Matrix (Fin k) (Fin k) ℝ} {c δ : ℝ} {N : ℕ}

theorem grouped_U (f : J → List I) (hbase : T.base = S.base)
    (hf : ∀ j, T.branch j = S.act (f j)) (w : List J) :
    T.U w = S.U (w.flatMap f) := by
  induction w with
  | nil => simp [U,act,hbase]
  | cons i w ih =>
    rw [U_cons, hf, ih, List.flatMap_cons, U, U, act_append, image_comp]

theorem grouped_length (f : J → List I) (h : ∀ j, (f j).length = N)
    (w : List J) : (w.flatMap f).length = N * w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem UniformRows.rate (H : S.UniformRows A c δ) :
    0 < -Real.log (1-c) :=
  neg_pos.mpr (Real.log_neg (sub_pos.mpr H.lt) (sub_lt_self _ H.pos))

theorem UniformRows.grouped (H : S.UniformRows A c δ) (f : J → List I)
    (hbase : T.base = S.base) (hf : ∀ j, T.branch j = S.act (f j))
    (hlen : ∀ j, (f j).length = N) :
    T.Shrinks (δ⁻¹ * δ⁻¹) (-Real.log (1-c) * N) := by
  intro w _
  rw [grouped_U f hbase hf]
  have he := H.diam (w.flatMap f)
  rw [grouped_length f hlen, Nat.cast_mul, ← mul_assoc, neg_mul] at he
  exact he

theorem UniformRows.single (H : S.UniformRows A c δ) :
    S.Shrinks (δ⁻¹ * δ⁻¹) (-Real.log (1-c)) :=
  fun w _ ↦ H.diam w

end PMix.Tree.Branches
