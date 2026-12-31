module

public import PCoeff.CanopySample
public import PCoeff.LineageScans
public import PMix.RoofTrail
public import PMix.TrailPiece
public import PMix.TrailStep
public import PMix.TrailDomain

/-! # Stable finite words of the suspension flow away from cut lines -/
@[expose] public section
noncomputable section

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

inductive Trail (P : Rows (Fin (n+2))) (w r : Row (n+2)) : Plane → List (Fin (n+2)) → Plane → Prop
  | hit {p : Plane} (hp : p ∈ domain P w r) : Trail P w r p [] p
  | cross {p : Plane} {l : List (Fin (n+2))} {i : Fin (n+2)} {q : Plane} (hi : p.1 ∈ piece P.top w i) (hy : r i ≤ p.2)
      (hs : Trail P w r (P.iet w p.1,p.2-r i) l q) :
      Trail P w r p (i::l) q

variable {P : Rows (Fin (n+2))}

theorem Trail.ends (a : Trail P w r p l q) : q ∈ domain P w r := by
  induction a with
  | hit h => exact h
  | cross _ _ _ ih => exact ih

theorem trail_exists (hp₀ : P.Valid) (hw : ∀ i, 0 < w i) (hr : ∀ i, δ ≤ r i) (hd : 0 < δ)
    (hp : p.1 ∈ base w) (hy : 0 ≤ p.2) : ∃ l q, Trail P w r p l q := by
  obtain ⟨m,hm⟩ := exists_nat_gt (p.2 / δ)
  rw [div_lt_iff₀ hd] at hm
  induction m generalizing p with
  | zero => simp only [Nat.cast_zero,zero_mul] at hm; exact (not_lt.mpr hy hm).elim
  | succ m ih =>
    obtain ⟨i,hi⟩ := hp₀.top_cover hp
    by_cases he : p.2 < r i
    · exact ⟨[],p,.hit ⟨i,hi,hy,he⟩⟩
    push Not at he
    rw [Nat.cast_succ,add_mul,one_mul] at hm
    obtain ⟨l,q,hq⟩ := ih (p := (P.iet w p.1,p.2-r i))
      (hp₀.iet_mem hw hi) (sub_nonneg.mpr he)
      (by change p.2-r i < _; linarith [hr i])
    exact ⟨i::l,q,.cross hi he hq⟩

end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

variable (C : Sheet (n+2))

variable {J : Type*} {F : Filter J} {W Rr : J → Row (n+2)} {Z : J → Plane} {i : Fin (n+2)}

theorem fixed_Ico {a b c : ℝ} {u v z : J → ℝ} (fu : Tendsto u F (𝓝 a))
    (fv : Tendsto v F (𝓝 b)) (fz : Tendsto z F (𝓝 c)) (ha : c ≠ a) (hb : c ≠ b) :
    ∀ᶠ j in F, z j ∈ Ico (u j) (v j) ↔ c ∈ Ico a b := by
  rcases ha.lt_or_gt with h | h
  · filter_upwards [fz.eventually_lt fu h] with j hj
    simp [not_le.mpr h,not_le.mpr hj]
  rcases hb.lt_or_gt with k | k
  · filter_upwards [fu.eventually_lt fz h,fz.eventually_lt fv k] with j hj kj
    simp [h.le,hj.le,k,kj]
  filter_upwards [fv.eventually_lt fz k] with j kj
  simp [not_lt.mpr k.le,not_lt.mpr kj.le]

include C in
theorem fixed_piece {u : J → ℝ} {z : ℝ} (fw : Tendsto W F (𝓝 C.w))
    (fu : Tendsto u F (𝓝 z)) (hz : z ∉ C.field) (i : Fin (n+2)) :
    ∀ᶠ j in F, u j ∈ piece C.row.top (W j) i ↔
      z ∈ piece C.row.top C.w i := by
  have fl := ((PMix.Reversal.Figure.position_cont C.row.top i).tendsto _).comp fw
  have fi := ((continuous_apply i).tendsto _).comp fw
  have he : position C.row.top C.w = C.L := rfl
  refine fixed_Ico fl (fl.add fi) fu ?_ ?_
  · rw [he]; exact fun h ↦ hz (h.symm ▸ C.kL i)
  · rw [he]; exact fun h ↦ hz (h.symm ▸ C.field.add_mem (C.kL i) (C.kw i))

end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

variable (C : Sheet (n+2))

variable {J : Type*} {F : Filter J} {W Rr : J → Row (n+2)} {Z : J → Plane} {i : Fin (n+2)}

include C in
theorem fixed_step (fw : Tendsto W F (𝓝 C.w))
    {u : J → ℝ} {z : ℝ} (fu : Tendsto u F (𝓝 z)) (hz : z ∉ C.field)
    (hi : z ∈ piece C.row.top C.w i) :
    Tendsto (fun j ↦ C.row.iet (W j) (u j)) F (𝓝 (C.row.iet C.w z)) ∧
      C.row.iet C.w z ∉ C.field := by
  have h := C.valid
  rw [h.iet_apply C.pos hi]
  constructor
  · have fl := ((PMix.Reversal.Figure.position_cont C.row.top i).tendsto _).comp fw
    have fb := ((PMix.Reversal.Figure.position_cont C.row.bottom i).tendsto _).comp fw
    have hw : ∀ᶠ j in F, ∀ k, 0 < W j k := eventually_all.mpr fun k ↦
      (tendsto_pi_nhds.mp fw k).eventually (Ioi_mem_nhds (C.pos k))
    refine (fu.add (fb.sub fl)).congr' ?_
    filter_upwards [hw,fixed_piece C fw fu hz i] with j hwj hfj
    exact (h.iet_apply hwj (hfj.mpr hi)).symm
  · change z + (R C.row C.w i - L C.row C.w i) ∉ C.field
    intro hk
    apply hz
    simpa only [add_sub_cancel_right] using C.field.sub_mem hk (C.field.sub_mem (C.kR i) (C.kL i))

end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

variable (C : Sheet (n+2))

variable {J : Type*} {F : Filter J} {W Rr : J → Row (n+2)} {Z : J → Plane} {i : Fin (n+2)}

include C in
theorem fixed_domain (fw : Tendsto W F (𝓝 C.w)) (fr : Tendsto Rr F (𝓝 C.r))
    (fz : Tendsto Z F (𝓝 p)) (hu : p.1 ∉ C.field) (hv : p.2 ∉ C.field) :
    ∀ᶠ j in F, Z j ∈ domain C.row (W j) (Rr j) ↔ p ∈ domain C.row C.w C.r := by
  have hf : ∀ᶠ j in F, ∀ i, (Z j).2 ∈ Ico 0 (Rr j i) ↔ p.2 ∈ Ico 0 (C.r i) := by
    refine eventually_all.mpr fun i ↦ fixed_Ico tendsto_const_nhds
      (tendsto_pi_nhds.mp fr i) fz.snd_nhds ?_ ?_
    · exact fun h ↦ hv (h.symm ▸ C.field.zero_mem)
    exact fun h ↦ hv (h.symm ▸ C.kr i)
  filter_upwards [hf,eventually_all.mpr (fixed_piece C fw fz.fst_nhds hu)] with j hj kj
  simp only [domain,Set.mem_ofPred_eq]
  exact exists_congr fun i ↦ and_congr (kj i) (hj i)

end PMix.Lineage
end
