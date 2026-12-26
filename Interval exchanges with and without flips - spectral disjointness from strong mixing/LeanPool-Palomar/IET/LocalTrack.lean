module

public import IET.LocalPartial
public import IET.ChartMinimal

/-!
# An actual approximation sequence supplies the complete local geometry
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set IET.Compress IET.Return
open scoped Topology Function

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {L : Layout ι} {r : ι → ℝ}

/-- A tail of the approximating sequence, with a positive common cutoff
small enough to fit in every tower. -/
structure Track (T : ℝ → ℝ) (L : Layout ι) (r : ι → ℝ) where
  ε : ℕ → ℝ
  pos : ∀ n, 0 < ε n
  shrink : Tendsto ε atTop (𝓝 0)
  V : ∀ n, Approx T L r (ε n)
  c : ℝ
  hc : 0 < c
  fit : ∀ n i, Local.cutoff c (V n).B.a ≤ (V n).h i

theorem Layout.nonempty (L : Layout ι) : Nonempty ι := by
  by_contra! h
  have he := L.sum
  simp at he

theorem choose_tail {e : ℕ → ℝ} (ht : Tendsto e atTop (𝓝 0))
    (V : ∀ n, Approx T L r (e n)) (hr : ∀ i, 0 < r i) :
    ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ n i,
      Local.cutoff c (V (n+N)).B.a ≤ (V (n+N)).h i := by
  have := L.nonempty
  have ha := squeeze_zero (fun n => (V n).B.pos.le) (fun n => (V n).small) ht
  have hk (i : ι) : Tendsto (fun n => (V n).B.a * (((V n).h i : ℤ) : ℝ)) atTop (𝓝 (r i)) := by
    simp only [Int.cast_natCast]
    exact approx_tendsto ht fun n => (V n).time i
  obtain ⟨c, hc, _, hfit⟩ := Local.choose_cutoff (k := fun n i => (V n).h i)
    (fun n => (V n).B.pos) ha hr hk
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfit
  refine ⟨N, c, hc, fun n i => ?_⟩
  exact_mod_cast (hN (n+N) (Nat.le_add_left _ _) i).le

theorem Realized.track (h : Realized T L r) (hr : ∀ i, 0 < r i) :
    Nonempty (Track T L r) := by
  obtain ⟨e, he, ht, hd⟩ := approximants h
  let V (n : ℕ) := (hd n).some
  obtain ⟨N,c,hc,hfit⟩ := choose_tail ht V hr
  exact ⟨⟨fun n => e (n+N), fun n => (he _).1, ht.comp (tendsto_add_atTop_nat N),
    fun n => V (n+N), c, hc, hfit⟩⟩

namespace Track

variable (P : Track T L r) (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T)

def q (n : ℕ) := Local.cutoff P.c (P.V n).B.a
def k (n : ℕ) (i : ι) : ℤ := (P.V n).h i
def clocks := IET.Clock.integers ∘ P.k

theorem small : Tendsto (fun n => (P.V n).B.a) atTop (𝓝 0) :=
  squeeze_zero (fun n => (P.V n).B.pos.le) (fun n => (P.V n).small) P.shrink

theorem scales : IET.Clock.Scales P.clocks (IET.Clock.roof r) := by
  apply IET.Clock.scales_of_letters P.k (fun n => (P.V n).B.a) r P.small (m := 1) zero_lt_one
  intro i
  simp only [one_mul,k,Int.cast_natCast]
  exact approx_tendsto P.shrink fun n => (P.V n).time i

def tower (n : ℕ) := (P.V n).partialTower h ho (P.pos n) (P.q n) (P.fit n)
def reference (i : ι) (n : ℕ) := (P.V n).reference h ho (P.pos n) (P.fit n) i

theorem advances (n : ℕ) : (P.tower h ho n).Advances T := by
  intro i j hij
  apply Eventually.of_forall
  intro y
  change T (T^[i.val] ((P.V n).B.coord y)) = T^[j.val] ((P.V n).B.coord y)
  rw [← hij, Function.iterate_succ_apply']

theorem witness (i : ι) :
    Nonempty (Local.Witness T (P.tower h ho) (L.src i)) := by
  have hpart (n : ℕ) (l : Fin (P.tower h ho n).q) :
      ∃ z, (P.reference h ho i n).part l ⊆ Icc z (z + (P.tower h ho n).a) := by
    obtain ⟨z,hz⟩ := (P.V n).floor_core i (l := l.val) (l.isLt.le.trans (P.fit n i))
    refine ⟨z,?_⟩
    change (P.V n).floorSet (L.core i (P.ε n)) l.val ⊆ Icc z (z + (P.V n).B.a)
    rw [hz]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨h₁,h₂⟩ := L.src_sub i (L.core_src_sub i (P.pos n).le hx)
    unfold Local.affine
    exact ⟨le_add_of_nonneg_right (mul_nonneg (P.V n).B.pos.le h₁.le),
      add_le_add_right (mul_le_of_le_one_right (P.V n).B.pos.le h₂.le) _⟩
  choose z hz using hpart
  refine ⟨Local.interval_witness (u := P.tower h ho) (P.reference h ho i) P.hc ?_
    (L.core_limit P.pos P.shrink i) (P.advances h ho) P.small (fun _ => rfl) z hz⟩
  rw [L.src_length]
  exact L.pos i

theorem returns (n : ℕ) (R : ℝ → ℝ)
    (hr : ∀ᵐ z ∂uniform, ∀ i, z ∈ L.core i (P.ε n) → R z = z + (P.V n).d i)
    (i : ι) : (P.tower h ho n).Returns T R
      (L.core i (P.ε n) ∩ R ⁻¹' L.good (P.ε n)) (P.k n i) := by
  refine ⟨(P.V n).h i, rfl, ?_⟩
  filter_upwards [hr] with y hy hm
  refine ⟨mem_iUnion.mpr ⟨i,hm.1⟩, hm.2, ?_⟩
  intro l
  change T^[(P.V n).h i] (T^[l.val] ((P.V n).B.coord y)) =
    T^[l.val] ((P.V n).B.coord (R y))
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
    ((P.V n).good i).shift y hm.1, hy i hm.1]

theorem charts : Nonempty (Local.Charts T L.map uniform L.src (P.tower h ho) P.k) := by
  obtain ⟨R, hR, hs, hlim, hcut⟩ := approximate_returns P.V h ho P.pos P.shrink
  exact ⟨⟨R, fun n i => L.core i (P.ε n) ∩ R n ⁻¹' L.good (P.ε n),
    fun n _ => measurableSet_Ioo.inter ((L.good_meas _).preimage (hR n).measurable),
    hR, hlim, hcut, fun i => .of_forall fun n => P.returns h ho n _ (hs n) i⟩⟩

theorem charts_clock [DecidableEq ι] : Nonempty (Local.Charts T L.map uniform L.src
    (P.tower h ho) (fun n i => P.clocks n (Pi.single i 1))) := by
  simp only [clocks, Function.comp_apply, IET.Clock.integers_single]
  exact P.charts h ho

end Track

end IET.Chart

end
