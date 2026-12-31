module

public import PMix.ZipArea

/-! # Concatenation of normalized return paths -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

namespace Return
variable (C : B.Rows) (D : T.Rows)


variable {M : Subfield ℝ} {g : M} {U : Board g n} {a : ℝ}

theorem identity (B : Board e n) : Return B B 1 := by
  refine ⟨one_pos,[],Walk.nil _,?_⟩
  simp [product]

theorem comp (F : Return B T c) (G : Return T U a) : Return B U (c*a) := by
  obtain ⟨l,hl,hx,hy⟩ := F.path
  obtain ⟨m,hm,hw,hr⟩ := G.path
  refine ⟨mul_pos F.pos G.pos,l++m,hl.append hm,?_,?_⟩
  · rw [hx,hw,product_append,← mulVec_mulVec,← smul_smul, ← mulVec_smul]
  rw [product_append,← vecMul_vecMul,← hy,smul_vecMul,← hr,smul_smul,mul_inv]

theorem unit (p : C.Points) : unwrap C C 1 p = p := by
  rw [unwrap_read,one_mul,inv_one,one_mul]
  exact C.put_inside p

theorem compose (E : U.Rows) (F : Return B T c) (G : Return T U a) (p : E.Points) :
    unwrap C D c (unwrap D E a p) = unwrap C E (c*a) p := by
  rw [unwrap_read D E,F.on_put C D (G.enters D E (x := (E.read p).1)
    (E.top p.val.1).property),unwrap_read C E,mul_inv,mul_assoc,mul_assoc]

end Return
end PMix.Zip
