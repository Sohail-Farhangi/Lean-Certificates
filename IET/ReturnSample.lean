module
public import IET.ReturnData

/-! # Finite-alphabet return samples with shrinking mesh -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Return
noncomputable section
open Compress

variable {T : ℝ → ℝ} {ι : Type} {b : ℝ}

structure Sample (T : ℝ → ℝ) (ι : Type) (b : ℝ) where
  u : ℝ
  v : ℝ
  hu : 0 ≤ u
  hv : v ≤ 1
  lt : u < v
  D : Family T u v
  labels : ι ≃ ↥D.pieces
  lower : ∀ p ∈ D.pieces, b ≤ (v-u) * D.height p

theorem subsequence_card {N : ℕ} (c : ℕ → ℕ) (h : ∀ n, c n ≤ N) :
    ∃ (k : ℕ) (s : ℕ → ℕ), StrictMono s ∧ ∀ i, c (s i) = k := by
  let f (n : ℕ) : Fin (N+1) := ⟨c n, Nat.lt_succ_of_le (h n)⟩
  obtain ⟨k,s,hs,he⟩ := CompactSpace.tendsto_subseq f
  have he' : ∀ᶠ i in atTop, f (s i) = k := he.eventually (show ∀ᶠ x in 𝓝 k, x = k by simp [nhds_discrete])
  obtain ⟨m,hm⟩ := eventually_atTop.1 he'
  exact ⟨k.val, fun i => s (m+i), hs.comp (strictMono_id.const_add m), fun i =>
    congrArg Fin.val (hm _ (Nat.le_add_right _ i))⟩

theorem samples (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T)
    {f : Lp ℂ 2 uniform} (hl : Live h.preserves f) :
    ∃ (b : ℝ) (k : ℕ) (S : ℕ → Sample T (Fin k) b), 0 < b ∧
      Tendsto (fun n => (S n).v - (S n).u) atTop (𝓝 0) := by
  classical
  obtain ⟨N,B,hb,hs⟩ := controlled h ho hl
  choose u v D hu hv ht he hn hh using
    fun n : ℕ => hs (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨k,s,hmono,hk⟩ := subsequence_card _ hn
  have heq (n : ℕ) : Fintype.card (Fin k) = Fintype.card ↥(D (s n)).pieces := by
    rw [Fintype.card_fin, Fintype.card_coe, hk]
  let S (n : ℕ) : Sample T (Fin k) B :=
    ⟨_,_,hu (s n),hv (s n),ht (s n),D (s n),Fintype.equivOfCardEq (heq n),hh (s n)⟩
  refine ⟨B,k,S,hb,?_⟩
  exact squeeze_zero (fun n => (sub_pos.mpr (ht (s n))).le) (fun n => he (s n))
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hmono.tendsto_atTop)

namespace Sample
variable (S : Sample T ι b)

def size := S.v - S.u
def pair (i : ι) := (S.labels i).val
def x (i : ι) := ((S.pair i).1 - S.u) / S.size
def y (i : ι) := ((S.pair i).1 + S.D.delta (S.pair i) - S.u) / S.size
def width (i : ι) := ((S.pair i).2 - (S.pair i).1) / S.size
def height (i : ι) := S.D.height (S.pair i)
def area (i : ι) := S.height i * ((S.pair i).2 - (S.pair i).1)

theorem mem (i : ι) : S.pair i ∈ S.D.pieces := (S.labels i).property

theorem pos : 0 < S.size := sub_pos.mpr S.lt

theorem sum [Fintype ι] : ∑ i, S.width i = 1 := by
  unfold width pair
  rw [← Finset.sum_div, Equiv.sum_comp S.labels (fun p : ↥S.D.pieces => p.val.2 - p.val.1),
    Finset.sum_coe_sort S.D.pieces (fun p : ℝ × ℝ => p.2 - p.1), S.D.cell_sum S.hu S.hv S.lt]
  exact div_self S.pos.ne'

end Sample
end
end IET.Return
