module

public import Katznelson.Defs
public import Mathlib.Tactic.IntervalCases

/-! A real slope obtained by comparing two integer paths. -/
@[expose] public section
namespace Katznelson.Increments

variable {q : ℕ} {c : ℤ → Fin q} {R : Set ℕ}

def step (c : ℤ → Fin q) (n : ℕ) (x : ℤ) : ℤ :=
  let a : ℤ := (c (x+n)).val
  let b : ℤ := (c x).val
  a - b + if b < a then 0 else q

def Compatible (R : Set ℕ) (c : ℤ → Fin q) (g : ℕ) (b : ℤ → ℤ) : Prop :=
  (∀ t, (q : ℤ) ∣ b t - ((c (t+g)).val - (c t).val : ℤ)) ∧
  ∀ n ∈ R, 0 < n → ∀ x : ℤ,
    step c n (x+g) - step c n x = b (x+n) - b x

theorem step_congr (c : ℤ → Fin q) (n : ℕ) (t : ℤ) :
    (q : ℤ) ∣ step c n t - ((c (t+n)).val - (c t).val : ℤ) := by
  simp only [step, add_sub_cancel_left]
  split <;> simp

theorem step_range (hc : Proper R c) {n : ℕ} (hn : n ∈ R) (hp : 0 < n) (x : ℤ) :
    1 ≤ step c n x ∧ step c n x ≤ (q : ℤ) - 1 := by
  have h := hc n hn hp x
  have ht := (c (x+n)).isLt
  have hs := (c x).isLt
  simp only [step]
  split <;> omega

theorem compatible_step (hsmall : q ≤ 3) (hc : Proper R c)
    {g : ℕ} (hg : g ∈ R) (hg0 : 0 < g) :
    Compatible R c g (step c g) := by
  refine ⟨step_congr _ _, ?_⟩
  intro n hn hn0 x
  have hd := dvd_sub
    (dvd_sub (step_congr c n (x+g)) (step_congr c n x))
    (dvd_sub (step_congr c g (x+n)) (step_congr c g x))
  rw [add_right_comm x (g : ℤ) (n : ℤ)] at hd
  have h₁ := step_range hc hn hn0 (x+g)
  have h₂ := step_range hc hn hn0 x
  have h₃ := step_range hc hg hg0 (x+n)
  have h₄ := step_range hc hg hg0 x
  have hq := (c x).isLt
  interval_cases q <;> norm_num at hd <;> omega

theorem Compatible.sub {g r : ℕ} {b d : ℤ → ℤ}
    (h : Compatible R c g b) (k : Compatible R c r d) (hle : r ≤ g) :
    Compatible R c (g-r) (fun t => b (t-r) - d (t-r)) := by
  constructor
  · intro t
    have ht := dvd_sub (h.1 (t-r)) (k.1 (t-r))
    rw [sub_add_cancel, show t - (r : ℤ) + g = t + ((g-r : ℕ) : ℤ) by omega] at ht
    convert ht using 1
    ring
  · intro n hn hp x
    have hb := h.2 n hn hp (x-r)
    have hd := k.2 n hn hp (x-r)
    rw [sub_add_cancel] at hd
    rw [show x - (r : ℤ) + g = x + ((g-r : ℕ) : ℤ) by omega] at hb
    dsimp only
    rw [show x + (n : ℤ) - r = x - r + n by omega]
    omega

theorem common_generator (hsmall : q ≤ 3) (hc : Proper R c)
    (hnon : ∃ r ∈ R, 0 < r) :
    ∃ g : ℕ, 0 < g ∧ (∃ b, Compatible R c g b) ∧ ∀ n ∈ R, 0 < n → g ∣ n := by
  classical
  let Q := fun n => 0 < n ∧ ∃ b, Compatible R c n b
  obtain ⟨r,hr,hpos⟩ := hnon
  have hQ : ∃ n, Q n := ⟨r,hpos,_,compatible_step hsmall hc hr hpos⟩
  let g := Nat.find hQ
  obtain ⟨hg,b,hb⟩ := Nat.find_spec hQ
  refine ⟨g,hg,⟨b,hb⟩,?_⟩
  have hd : ∀ n, Q n → g ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      have hle : g ≤ n := Nat.find_min' hQ h
      rcases h with ⟨hn,d,hh⟩
      by_cases he : n = g
      · exact he.symm ▸ dvd_refl _
      have hm := ih (n-g) (by omega) ⟨by omega, _, hh.sub hb hle⟩
      simpa [Nat.sub_add_cancel hle] using dvd_add hm (dvd_refl g)
  exact fun n hn hp => hd n ⟨hp,_,compatible_step hsmall hc hn hp⟩

def path (b : ℤ → ℤ) (g : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => path b g i + b (i * g : ℤ)

variable {g : ℕ} {b : ℤ → ℤ}

theorem path_congr (h : Compatible R c g b) (i : ℕ) :
    (q : ℤ) ∣ path b g i - ((c (i*g : ℤ)).val - (c 0).val : ℤ) := by
  induction i with
  | zero => simp [path]
  | succ i ih =>
    rw [path, Nat.cast_succ, add_mul, one_mul]
    convert dvd_add ih (h.1 (i*g : ℤ)) using 1
    ring

def offset (b : ℤ → ℤ) (g : ℕ) (c : ℤ → Fin q) (k : ℕ) : ℤ :=
  path b g k - step c (k*g) 0

theorem offset_dvd (h : Compatible R c g b) (k : ℕ) :
    (q : ℤ) ∣ offset b g c k := by
  have hd := dvd_sub (path_congr h k) (step_congr c (k*g) 0)
  rw [zero_add,Nat.cast_mul] at hd
  simpa [offset, sub_sub_sub_cancel_right] using hd

theorem offset_path (h : Compatible R c g b) {k : ℕ} (hk : k*g ∈ R)
    (hp : 0 < k*g) (i : ℕ) :
    path b g (i+k) - path b g i = step c (k*g) (i*g : ℤ) + offset b g c k := by
  induction i with
  | zero => simp [path, offset]
  | succ i ih =>
    have hd := h.2 _ hk hp (i*g : ℤ)
    rw [Nat.cast_mul] at hd
    rw [Nat.succ_add, path, path, Nat.cast_succ, Nat.cast_add, add_mul,
        add_mul, one_mul]
    omega

theorem path_bounds (h : Compatible R c g b) (hc : Proper R c) {k : ℕ}
    (hk : k*g ∈ R) (hp : 0 < k*g) (l : ℕ) :
    (l : ℝ) * (1 + offset b g c k) ≤ (path b g (l*k) : ℝ) ∧
    (path b g (l*k) : ℝ) ≤ (l : ℝ) * ((q : ℝ) - 1 + offset b g c k) := by
  induction l with
  | zero => simp [path]
  | succ l ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    have h₁ : (1 : ℝ) ≤ (step c (k*g) ((l*k : ℕ)*g : ℤ) : ℝ) := by
      exact_mod_cast (step_range hc hk hp (((l*k : ℕ) : ℤ)*g)).1
    have h₂ : (step c (k*g) ((l*k : ℕ)*g : ℤ) : ℝ) ≤ (q : ℝ) - 1 := by
      exact_mod_cast (step_range hc hk hp (((l*k : ℕ) : ℤ)*g)).2
    have h₃ := congrArg (Int.cast (R := ℝ)) (offset_path h hk hp (l*k))
    rw [Int.cast_add, Int.cast_sub] at h₃
    constructor <;> linarith

/-- Compare paths of lengths kl and lk. There is a common slope even
when the set of steps is infinite. -/
theorem slope_exists (h : Compatible R c g b) (hc : Proper R c)
    (hne : ∃ k : ℕ, k*g ∈ R ∧ 0 < k*g) :
    ∃ v : ℝ, ∀ k : ℕ, k*g ∈ R → 0 < k*g →
      1 ≤ (k : ℝ) * v - offset b g c k ∧
        (k : ℝ) * v - offset b g c k ≤ (q : ℝ) - 1 := by
  let S := {x : ℝ | ∃ k : ℕ, k*g ∈ R ∧ 0 < k*g ∧
    x = (1 + offset b g c k) / (k : ℝ)}
  have hb (l : ℕ) (hl : l*g ∈ R) (hp : 0 < l*g) :
      ((q : ℝ) - 1 + offset b g c l) / (l : ℝ) ∈ upperBounds S := by
    rintro _ ⟨k,hk,hk0,rfl⟩
    have hk' := show 0 < k from Nat.pos_of_ne_zero (by intro he; simp [he] at hk0)
    have hl' := show 0 < l from Nat.pos_of_ne_zero (by intro he; simp [he] at hp)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_comm, mul_comm _ (k : ℝ)]
    exact (path_bounds h hc hk hk0 l).1.trans (by
      rw [Nat.mul_comm l k]
      exact (path_bounds h hc hl hp k).2)
  obtain ⟨l,hl,hl0⟩ := hne
  have hS : S.Nonempty := ⟨_,l,hl,hl0,rfl⟩
  refine ⟨sSup S, fun k hk hk0 => ?_⟩
  have hk' := show 0 < k from Nat.pos_of_ne_zero (by intro he; simp [he] at hk0)
  have lo := le_csSup (s := S) ⟨_,hb _ hl hl0⟩ (show (1 + (offset b g c k : ℝ)) / k ∈ S from ⟨k,hk,hk0,rfl⟩)
  have hi := csSup_le hS (hb k hk hk0)
  rw [div_le_iff₀ (by positivity)] at lo
  rw [le_div_iff₀ (by positivity)] at hi
  constructor <;> linarith

end Katznelson.Increments
