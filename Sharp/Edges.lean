module

public import Sharp.Spectrum

/-! # Hamming edges as ordered pairs -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

variable {n : ℕ}

def edges (n d : ℕ) : Finset (Cube n × Cube n) := univ.filter fun z => distH z.1 z.2 = d

def within (B : Finset (Cube n)) (d : ℕ) :=
  (edges n d).filter fun z => z.1 ∈ B ∧ z.2 ∈ B

def dens (B : Finset (Cube n)) : ℝ := (#B:ℝ)/2^n

def edgeProb (B : Finset (Cube n)) (d : ℕ) : ℝ :=
  (#(within B d):ℝ)/(2^n * (n.choose d:ℝ))

def ind (B : Finset (Cube n)) (x : Cube n) : ℝ := if x ∈ B then 1 else 0

@[simp] theorem mem_edges {x y : Cube n} {d : ℕ} : (x,y) ∈ edges n d ↔ distH x y = d := by
  simp [edges]

@[simp] theorem mem_within {x y : Cube n} {d : ℕ} {B : Finset (Cube n)} :
    (x,y) ∈ within B d ↔ distH x y = d ∧ x ∈ B ∧ y ∈ B := by
  simp [within]

theorem ed_count (n d : ℕ) : #(edges n d) = 2^n * n.choose d := by
  have e (x : Cube n) : (∑ y : Cube n, if distH x y = d then 1 else 0) = n.choose d := by
    calc
      _ = ∑ z : Cube n, if wt z = d then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
      _ = _ := by rw [← sum_filter, sum_const, sphere_card]; simp
  rw [show #(edges n d) = ∑ _ ∈ edges n d, (1:ℕ) by simp,
    edges, sum_filter, Fintype.sum_prod_type]
  simp_rw [e]
  simp

theorem dens_nn (B : Finset (Cube n)) : 0 ≤ dens B := by unfold dens; positivity

theorem dens_le (B : Finset (Cube n)) : dens B ≤ 1 := by
  rw [dens, div_le_one (by positivity)]
  exact_mod_cast (card_le_univ B).trans_eq (card_cube n)

theorem avg_ind (B : Finset (Cube n)) : avg (ind B) = dens B := by
  unfold avg ind dens
  simp

theorem dot_ind (B : Finset (Cube n)) : dot (ind B) (ind B) = dens B := by
  rw [← avg_ind]
  have e (x : Cube n) : ind B x * ind B x = ind B x := by
    by_cases h : x ∈ B <;> simp [ind,h]
  simp only [dot,e]

theorem ind_nonneg (B : Finset (Cube n)) (x : Cube n) : 0 ≤ ind B x := by
  unfold ind
  split <;> norm_num

theorem pn_ind (B : Finset (Cube n)) {p : ℝ} (hp : 0 < p) :
    pn p (ind B) = dens B ^ p⁻¹ := by
  rw [pn, ← avg_ind]
  have a (x : Cube n) : (ind B x)^p = ind B x := by
    by_cases h : x ∈ B <;> simp [ind,h,hp.ne']
  simp_rw [a]


theorem dot_sphere (f : Cube n → ℝ) (d : ℕ) :
    dot f (sphereAvg d f) = (∑ e ∈ edges n d, f e.1 * f e.2) / (2^n * n.choose d) := by
  rw [dot, avg, edges, sum_filter, Fintype.sum_prod_type, mul_comm (2^n : ℝ), ← div_div]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  rw [sphereAvg, conv, mul_sum, sum_div]
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro z
  change f x * (sphereMass d z * f (x+z)) =
    (if distH x (x+z) = d then f x * f (x+z) else 0) / _
  have a : distH x (x+z) = wt z := by rw [distH, ← add_assoc, cube_double, zero_add]
  by_cases h : wt z = d <;> simp [sphereMass,a,h]
  ring

theorem edge_id (B : Finset (Cube n)) (d : ℕ) :
    dot (ind B) (sphereAvg d (ind B)) = edgeProb B d := by
  rw [dot_sphere, edgeProb]
  congr 1
  have h (e : Cube n × Cube n) : ind B e.1 * ind B e.2 =
      if e.1 ∈ B ∧ e.2 ∈ B then 1 else 0 := by
    by_cases a : e.1 ∈ B <;> simp [ind,a]
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl


theorem edgeProb_mono {B E : Finset (Cube n)} (h : E ⊆ B) (d : ℕ) :
    edgeProb E d ≤ edgeProb B d := by
  have he : within E d ⊆ within B d := by
    rintro ⟨x,y⟩ he
    obtain ⟨a,b,c⟩ := mem_within.mp he
    exact mem_within.mpr ⟨a,h b,h c⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card he) (by positivity)

theorem wal_cases (x z : Cube n) : wal x z = 1 ∨ wal x z = -1 :=
  eq_or_eq_neg_of_abs_eq (by rw [wal_abs])

theorem parity_part (B : Finset (Cube n)) :
    ∃ E ⊆ B, dens B/2 ≤ dens E ∧ ∀ x ∈ E, ∀ y ∈ E, wal 1 x = wal 1 y := by
  let E := B.filter fun x => wal 1 x = 1
  let F := B.filter fun x => ¬wal 1 x = 1
  have e : #E + #F = #B := card_filter_add_card_filter_not _
  have ee (x : Cube n) (h : x ∈ E) : wal 1 x = 1 := (mem_filter.mp h).2
  have ff (x : Cube n) (h : x ∈ F) : wal 1 x = -1 :=
    (wal_cases 1 x).resolve_left (mem_filter.mp h).2
  rcases le_total (#E) (#F) with h|h
  · refine ⟨F,filter_subset _ _,?_,fun x hx y hy => (ff x hx).trans (ff y hy).symm⟩
    unfold dens
    field_simp
    exact_mod_cast (show #B ≤ 2 * #F by omega)
  · refine ⟨E,filter_subset _ _,?_,fun x hx y hy => (ee x hx).trans (ee y hy).symm⟩
    unfold dens
    field_simp
    exact_mod_cast (show #B ≤ 2 * #E by omega)

theorem parity_avoid {B : Finset (Cube n)} (h : ∀ x ∈ B, ∀ y ∈ B, wal 1 x = wal 1 y)
    {d : ℕ} (hd : Odd d) : within B d = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨x,y⟩ he
  obtain ⟨e,hx,hy⟩ := mem_within.mp he
  have a := wal_one (x+y)
  change wt (x+y) = d at e
  rw [wal_add, e, hd.neg_one_pow, h x hx y hy, ← wal_add, cube_double, wal_zero] at a
  norm_num at a

/-- The parity obstruction at all odd distances (last remark of Appendix A). -/
theorem odd_distance_failure (hn : 0 < n) :
    ∃ B : Finset (Cube n), dens B = 1/2 ∧ ∀ d : ℕ, Odd d → within B d = ∅ := by
  let B := univ.filter fun x : Cube n => wal 1 x = 1
  refine ⟨B,?_,fun d hd => parity_avoid (fun x hx y hy =>
    (show wal 1 x = 1 from (mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) hd⟩
  have he : (1 : Cube n) ≠ 0 := by
    intro e
    have a : (1:Bit) = 0 := congrFun e ⟨0,hn⟩
    exact one_ne_zero a
  have hid (x : Cube n) : ind B x = 1/2 * wal 1 x + 1/2 * 1 := by
    rcases wal_cases 1 x with h|h <;> norm_num [ind,B,h]
  rw [← avg_ind, show ind B = fun x => 1/2 * wal 1 x + 1/2 * 1 from funext hid,
    avg_linear, avg_const, avg, wal_sum, ite_eq_right he]
  ring

end Sharp
