module
public import Katznelson.ProbeSnap

/-! The graph on the product of fresh prime cycles receives a homomorphism from the uniform-exception graph. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

def Edge (s d M : ℕ) (a : Grid q) :=
  ∃ B : Finset (Axis r m), B.card ≤ d ∧
    ∀ i ∉ B, ‖signal (a i) - ch 1 (root s)‖ ≤ 3/(M:ℝ)

def Horiz (q : Axis r m → ℕ) (s d M : ℕ) (x y : Grid q) := Edge s d M (y-x)

omit [∀ i, NeZero (q i)] in
theorem transport {p K : ℕ} [Fact p.Prime] (hK : 2 ≤ K)
    (hd : 3*K ≤ d) (ha : d < Fintype.card (Axis r m))
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    {a : ℤ} (h : (a:ZMod p) ≠ 0)
    (ht : ‖ch a (root p) - ch 1 (root s)‖ ≤ 1/(M:ℝ)) :
    High (Horiz q s d M) K := by
  let e := Fintype.equivFin (Axis r m)
  let f (x : Hamming.Word (Fintype.card (Axis r m)) p) : Grid q := fun i => snap (q i) (x (e i))
  intro c
  obtain ⟨x,y,_,hx,hc⟩ := (Hamming.uniform_exception hK h
    ((Hamming.budget_bound (p:=p) (by omega : 0 < K)).trans (by omega)) ha).2 (c ∘ f)
  refine ⟨f x,f y,?_,hc⟩
  let B := univ.filter fun i => y i - x i ≠ (a:ZMod p)
  refine ⟨B.map e.symm.toEmbedding,by rw [card_map]; exact hx,?_⟩
  intro i hi
  have he : y (e i) - x (e i) = (a:ZMod p) := by
    by_contra hn
    exact hi (mem_map.mpr ⟨e i,mem_filter.mpr ⟨mem_univ _,hn⟩,e.symm_apply_apply i⟩)
  have : NeZero (q i) := ⟨(lt_of_le_of_lt (Nat.zero_le _) (hq i)).ne'⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ch a (root p)) _).trans
    ((add_le_add (next_snap (hq i) hM he) ht).trans (le_of_eq (by ring)))


omit [∀ i, NeZero (q i)] in
theorem high {K : ℕ} (hK : 2 ≤ K)
    (hd : 3*K ≤ d) (ha : d < Fintype.card (Axis r m))
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (hs : 3/(M:ℝ) < ‖1 - ch 1 (root s)‖) :
    High (Horiz q s d M) K := by
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (M^2+1)
  have : Fact p.Prime := ⟨hpp⟩
  have ht := tuned (p:=p) (by omega : M^2 < p) hM s 1
  refine transport hK hd ha hq hM ?_ ht
  intro he
  rw [← sig_int,he,sig_zero] at ht
  exact hs.not_ge (ht.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

omit [∀ i, NeZero (q i)] in
theorem loopless (ha : d < Fintype.card (Axis r m))
    (hs : 3/(M:ℝ) < ‖1 - ch 1 (root s)‖) (x : Grid q) :
    ¬ Horiz q s d M x x := by
  rintro ⟨B,hb,h⟩
  obtain ⟨i,hi⟩ : ∃ i, i ∉ B := by
    by_contra! hn
    have he := card_le_card (show univ ⊆ B from fun i _ => hn i)
    rw [card_univ] at he
    omega
  have he := h i hi
  rw [sub_self,Pi.zero_apply,sig_zero] at he
  exact hs.not_ge he

end Katznelson.Probes
end
