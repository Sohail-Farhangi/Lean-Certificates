module
public import IET.ReturnGeometry

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace IET.Return

variable {a b x y l r : ℝ} {T : ℝ → ℝ} {J F B s : Set ℝ} {μ : Measure ℝ} {n m : ℕ}

theorem same_side (hs : IsPreconnected s) (hx : x ∈ s) (hy : y ∈ s)
    {g : ℝ → ℝ} (hg : ContinuousOn g s)
    (h : ∀ z ∈ s, g z ≠ l ∧ g z ≠ r) (h₀ : g x ∈ Ioo l r) : g y ∈ Ioo l r := by
  constructor
  · by_contra! he
    obtain ⟨z,hz,e⟩ := hs.intermediate_value hy hx hg (show l ∈ Icc (g y) (g x) from ⟨he,h₀.1.le⟩)
    exact (h z hz).1 e
  · by_contra! he
    obtain ⟨z,hz,e⟩ := hs.intermediate_value hx hy hg (show r ∈ Icc (g x) (g y) from ⟨h₀.2.le,he⟩)
    exact (h z hz).2 e

/-- On a component avoiding the finitely many barriers one returning point
determines all return times and all translations through the final image. -/
theorem branch (ho : ∀ z ∈ Ioo a b, z ∉ F → ∃ d : ℝ, ∀ᶠ y in 𝓝 z, T y = y + d)
    (hs : IsPreconnected s) (hj : s ⊆ Ioo l r)
    (hb : ∀ z ∈ s, ∀ k, Prefix a b T (Ioo l r) z k →
      T^[k] z ∉ insert a (insert b (insert l (insert r F))))
    (hx : x ∈ s) (hr : First a b T (Ioo l r) x n) :
    (∀ y ∈ s, First a b T (Ioo l r) y n) ∧
      ∀ k ≤ n, ∃ d : ℝ, ∀ y ∈ s, T^[k] y = y + d := by
  have hh (k : ℕ) (hk : k ≤ n) :
      (∀ y ∈ s, Prefix a b T (Ioo l r) y k) ∧
      ∃ d : ℝ, ∀ y ∈ s, T^[k] y = y + d := by
    induction k with
    | zero =>
      exact ⟨fun y hy => ⟨hj hy, by simp, by simp⟩, 0, fun _ _ => by simp⟩
    | succ k ih =>
      have hkn : k < n := hk
      obtain ⟨hp, d, hd⟩ := ih hkn.le
      have hc : ContinuousOn T^[k] s :=
        (continuous_id.add continuous_const).continuousOn.congr (show EqOn _ (fun z => z + d) s
          from fun z hz => hd z hz)
      have ha (z : ℝ) (hz : z ∈ s) :
          T^[k] z ≠ a ∧ T^[k] z ≠ b ∧ T^[k] z ≠ l ∧ T^[k] z ≠ r ∧ T^[k] z ∉ F := by
        simpa only [mem_insert_iff, not_or] using hb z hz k (hp _ hz)
      have hg (z : ℝ) (hz : z ∈ s) : Regular a b T (T^[k] z) := by
        have h₁ := same_side hs hx hz hc (fun w hw => ⟨(ha w hw).1, (ha w hw).2.1⟩)
          (hr.reg k hkn).1
        exact ⟨h₁, ho _ h₁ (ha z hz).2.2.2.2⟩
      constructor
      · intro y hy
        refine ⟨hj hy, ?_, ?_⟩
        · intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he | rfl
          · exact (hp _ hy).reg i he
          exact hg y hy
        intro i h₁ hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he | rfl
        · exact (hp _ hy).avoids i h₁ he
        intro hhit
        exact hr.avoids _ h₁ hkn (same_side hs hy hx hc
          (fun w hw => ⟨(ha w hw).2.2.1, (ha w hw).2.2.2.1⟩) hhit)
      refine ⟨T (T^[k] x) - x, ?_⟩
      intro y hy
      have hg' : ∀ z ∈ T^[k] '' s, Regular a b T z := by
        rintro _ ⟨z,hz,rfl⟩
        exact hg z hz
      have he := Regular.const (hs.image _ hc) hg'
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      rw [Function.iterate_succ_apply']
      linarith [hd x hx, hd y hy]
  refine ⟨?_, fun k hk => (hh k hk).2⟩
  obtain ⟨hp,d,hd⟩ := hh n le_rfl
  intro y hy
  have hc : ContinuousOn T^[n] s :=
    (continuous_id.add continuous_const).continuousOn.congr (show EqOn _ (fun z => z + d) s
      from fun z hz => hd z hz)
  refine ⟨hp _ hy, hr.pos, same_side hs hx hy hc ?_ hr.hit⟩
  intro z hz
  have h := hb z hz n (hp z hz)
  simp only [mem_insert_iff, not_or] at h
  exact ⟨h.2.2.1, h.2.2.2.1⟩

end IET.Return
