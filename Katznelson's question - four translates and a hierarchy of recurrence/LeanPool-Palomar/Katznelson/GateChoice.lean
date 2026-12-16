module
public import Katznelson.GateCompare

/-! The first trigger need not match the profile of the record in every coordinate. Only the particular question asked at its first rank is resolved. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

def hits (K : Cut) (x : View) (i : ℕ) :=
  (Finset.range K.n).filter (fun t => i ≤ t ∧ x.bad t)

def choice (K : Cut) (x : View) (i : ℕ) : Profile :=
  if h : (hits K x i).Nonempty then K.p ((hits K x i).min' h) else K.fallback

theorem in_hits {K : Cut} {x : View} {i t : ℕ} :
    t ∈ hits K x i ↔ t < K.n ∧ i ≤ t ∧ x.bad t = true := by simp [hits]

theorem choice_same {K : Cut} {x y : View} (h : ∀ t < K.n, y.bad t = x.bad t) :
    choice K y = choice K x := by
  funext i
  have hh : hits K y i = hits K x i := by
    ext t
    rw [in_hits,in_hits]
    by_cases ht : t < K.n
    · rw [h t ht]
    simp [ht]
  simp only [choice,hh]

theorem choice_next {K : Cut} {x : View} {i : ℕ} (h : x.bad i = false) :
    choice K x i = choice K x (i+1) := by
  have hh : hits K x i = hits K x (i+1) := by
    ext t
    rw [in_hits,in_hits]
    by_cases ht : i = t
    · subst i; simp [h]
    rw [show i ≤ t ↔ i+1 ≤ t by omega]
  simp only [choice,hh]

theorem Comparison.bit {K : Cut} {E : Set Record} {x u y : View}
    (D : Comparison K E x u y) (h : aux K y = aux K x)
    {r : Record} (hr : r ∈ E) :
    choice K x r.first (K.k r.first) = r.bit := by
  have hm : r.last ∈ hits K x r.first :=
    in_hits.mpr ⟨D.reach r hr,r.lt.le,(D.triggered h hr).1⟩
  have hn : (hits K x r.first).Nonempty := ⟨_,hm⟩
  let t := (hits K x r.first).min' hn
  have hle : t ≤ r.last := Finset.min'_le _ _ hm
  obtain ⟨ht,hi,hb⟩ := in_hits.mp ((hits K x r.first).min'_mem hn)
  rw [choice,dite_eq_left hn]
  rcases hle.eq_or_lt with he | he
  · change K.p t _ = _
    rw [he,D.answer r hr]
  by_contra hw
  have e := (D.moved h hr (show masked K r t from ⟨hi,he,hw⟩)).2.1
  rw [D.unchanged h ht,hb] at e
  contradiction

end Katznelson.Palette
end
