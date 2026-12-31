module

public import PMix.Marker
public import PMix.ReturnBranches

/-! # Cutting any marked loop into the first-return alphabet -/
@[expose] public section
noncomputable section
open Matrix PMix.Marker
namespace PMix.Rauzy

variable {k : ℕ} {r : Rows (Fin k)} {A B E : List (Arrow (Fin k))}

def expand (l : List (Gaps r A B)) := l.flatMap (fun i ↦ segment A B i.val)

theorem split_bad_gap (hA : Walk r A r) (hB : Walk r B r)
    (hp : 0 < (A ++ B).length) (hc : Clean (A ++ B)) (he : Walk r E r) (hn : ¬FirstGap r A B E) :
    ∃ u z, Walk r u r ∧ Walk r z r ∧ E = u ++ (A ++ B) ++ z ∧
      u.length < E.length ∧ z.length < E.length := by
  rw [FirstGap,and_iff_right he] at hn
  push Not at hn
  obtain ⟨u,hu,t,ht,hl⟩ := hn
  have heq : E ++ (A ++ B) = u ++ (A ++ B) ++ t := by
    suffices hh : B ++ (E ++ (A ++ B)) = B ++ (u ++ (A ++ B) ++ t) from
      List.append_cancel_left hh
    simpa only [marked,segment,List.append_assoc] using ht
  obtain ⟨z,hz⟩ := hc.break_at heq hl
  refine ⟨u,z,hu,?_,hz,hl,?_⟩
  · rw [hz] at he
    exact (hu.append (hA.append hB)).after he
  · rw [hz,List.length_append,List.length_append]
    omega

theorem factor_marked {E : List (Arrow (Fin k))} (hA : Walk r A r) (hB : Walk r B r)
    (hp : 0 < (A ++ B).length) (hc : Clean (A ++ B)) (he : Walk r E r) :
    ∃ w : List (Gaps r A B), expand w = segment A B E := by
  by_cases hn : FirstGap r A B E
  · exact ⟨[⟨E,hn⟩],by simp [expand]⟩
  obtain ⟨u,z,hu,hz,hh,hl,hl'⟩ := split_bad_gap hA hB hp hc he hn
  obtain ⟨l,hlw⟩ := factor_marked hA hB hp hc hu
  obtain ⟨v,hv⟩ := factor_marked hA hB hp hc hz
  refine ⟨l ++ v,?_⟩
  have h : expand (l ++ v) = expand l ++ expand v := List.flatMap_append
  rw [h,hlw,hv,hh]
  simp only [segment,List.append_assoc]
termination_by E.length

theorem product_expand (l : List (Gaps r A B)) :
    product ℝ (expand l) = (l.map returnMatrix).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change product ℝ (segment A B i.val ++ expand l) = returnMatrix i * (l.map returnMatrix).prod
    rw [product_append,ih]
    rfl

end PMix.Rauzy
