module
public import IET.ChartSegment

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section

variable {T : ℝ → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : Layout ι} {P : Layout κ} {C : Base} {i : ι} {j : κ}
    {u t : ℝ} {v ε : ℕ → ℝ}

def Layout.openCell (P : Layout κ) (j : κ) := Ioo (P.x j) (P.x j + P.w j)

theorem Layout.core_sub (P : Layout κ) (j : κ) {t : ℝ} (ht : 0 < t) :
    P.core j t ⊆ Ioo (0:ℝ) 1 :=
  Ioo_subset_Ioo (by linarith [(P.domain j).1]) (by linarith [(P.domain j).2])

theorem persistent {R : ℝ → Prop} (ht : 0 < t) (hv : Tendsto v atTop (𝓝 u))
    (h : ∀ z ∈ P.openCell j, R (C.coord z + u)) :
    ∀ᶠ n in atTop, ∀ z ∈ P.core j t, R (C.coord z + v n) := by
  have h₀ : Tendsto (fun n => (v n - u) / C.a) atTop (𝓝 0) := by
    simpa using (hv.sub_const u).div_const C.a
  filter_upwards [Metric.tendsto_nhds.mp h₀ t ht] with n hn
  rw [Real.dist_eq,sub_zero,abs_lt] at hn
  intro z hz
  have he : C.coord z + v n = C.coord (z + (v n - u) / C.a) + u := by
    unfold Base.coord
    field_simp [C.pos.ne']
    ring
  rw [he]
  exact h _ ⟨by linarith [hz.1,hn.1], by linarith [hz.2,hn.2]⟩

theorem persistent_core (ht : 0 < t) (hv : Tendsto v atTop (𝓝 u))
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ z ∈ P.openCell j, C.coord z + u ∈ L.openCell i) :
    ∀ᶠ n in atTop, ∀ z ∈ P.core j t, C.coord z + v n ∈ L.core i (ε n) := by
  have h₁ : Tendsto (fun n => v n - ε n) atTop (𝓝 u) := by simpa using hv.sub hε
  have h₂ : Tendsto (fun n => v n + ε n) atTop (𝓝 u) := by simpa using hv.add hε
  filter_upwards [persistent (R := fun x => x ∈ L.openCell i) ht h₁ h, persistent (R := fun x => x ∈ L.openCell i) ht h₂ h] with n hn hm
  intro z hz
  exact ⟨by linarith [(hn z hz).1],by linarith [(hm z hz).2]⟩

def Layout.shift (L : Layout ι) (i : ι) := L.y i - L.x i

/-- One limiting itinerary in a subinterval, with starting offset u. -/
inductive Walk (L : Layout ι) (C : Base) (s : Set ℝ) : ℝ → List ι → Prop where
  | single {u : ℝ} {i : ι} (inside : ∀ z ∈ s, C.coord z + u ∈ L.openCell i) :
      Walk L C s u [i]
  | cons {u : ℝ} {i : ι} {w : List ι}
      (inside : ∀ z ∈ s, C.coord z + u ∈ L.openCell i)
      (skip : ∀ z ∈ s, C.coord z + (u + L.shift i) ∉ C.J)
      (rest : Walk L C s (u + L.shift i) w) : Walk L C s u (i::w)

def cost {α : Type} [AddMonoid α] (g : ι → α) (w : List ι) := (w.map g).sum

omit [Fintype ι] in
@[simp] theorem cost_cons {α : Type} [AddMonoid α] (g : ι → α) (i : ι) (w : List ι) :
    cost g (i::w) = g i + cost g w := by simp [cost]

omit [Fintype ι] in
@[simp] theorem cost_nil {α : Type} [AddMonoid α] (g : ι → α) :
    cost g [] = 0 := by simp [cost]

variable {r : ι → ℝ} {D : ∀ n, Approx T L r (ε n)}

theorem time_limit (hε : Tendsto ε atTop (𝓝 0)) (D : ∀ n, Approx T L r (ε n))
    (w : List ι) : Tendsto (fun n => (D n).B.a * cost (D n).h w) atTop (𝓝 (cost r w)) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hh : Tendsto (fun n => (D n).B.a * (D n).h i) atTop (𝓝 (r i)) :=
      approx_tendsto hε (fun n => (D n).time i)
    simpa only [cost_cons, Nat.cast_add, mul_add] using hh.add ih

theorem shift_limit (hε : Tendsto ε atTop (𝓝 0)) (D : ∀ n, Approx T L r (ε n))
    (w : List ι) : Tendsto (fun n => cost (D n).d w) atTop (𝓝 (cost L.shift w)) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hh : Tendsto (fun n => (D n).d i) atTop (𝓝 (L.shift i)) :=
      approx_tendsto hε (fun n => (D n).horiz i)
    simpa only [cost_cons] using hh.add ih

theorem Walk.follow {w : List ι} (hw : Walk L C (P.openCell j) u w)
    (ht : 0 < t) (hε : Tendsto ε atTop (𝓝 0)) (D : ∀ n, Approx T L r (ε n))
    (hv : Tendsto v atTop (𝓝 u)) :
    ∀ᶠ n in atTop, Segment T (D n).B C (P.core j t) (v n)
      (v n + cost (D n).d w) (cost (D n).h w) := by
  induction hw generalizing v with
  | @single u i h =>
    filter_upwards [persistent_core ht hv hε h] with n hn
    simpa only [cost_cons,cost_nil,add_zero] using ((D n).good i).segment hn
  | @cons u i w h hs _ ih =>
    have hd : Tendsto (fun n => (D n).d i) atTop (𝓝 (L.shift i)) :=
      approx_tendsto hε (fun n => (D n).horiz i)
    have hv' : Tendsto (fun n => v n + (D n).d i) atTop (𝓝 (u + L.shift i)) := hv.add hd
    filter_upwards [persistent_core ht hv hε h,
      persistent (R := fun x => x ∉ C.J) ht hv' hs, ih hv'] with n hn hm he
    simpa only [cost_cons,add_assoc] using (((D n).good i).segment hn).join he hm

end
end IET.Chart
