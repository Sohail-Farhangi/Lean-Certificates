module

public import PCoeff.FabricVisits
public import PCoeff.LineageIsolation
public import PMix.AccessPath
public import PMix.AccessFactor
public import PMix.AccessWindow
public import PMix.AccessSizes

/-! # Carrying displacement lower bounds through all later returns -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

theorem visits (j : ℕ) : (P.rows A j).Visits (2*D.B) := by
  let t := (P.pt j).val.2.2.1
  let c := (P.pt j).val.2.1
  have F := A.returns (P.edge j)
  have hm : product ℝ (U.path [t]) = U.mat t := by
    rw [U.path_matrix]
    simp [multiply]
  have h := P.edge j
  have hx : Widths (U.path [t]) (P.pt j).val.1.1 (c • (P.pt (j+1)).val.1.1) :=
    (U.path_walk [t]).width_iff.mpr ⟨fun i ↦ mul_pos F.pos
      ((A.Frame (P.pt (j+1))).pos i),by rw [hm]; exact h.1⟩
  have hr : c⁻¹ • (P.pt (j+1)).val.1.2 =
      (P.pt j).val.1.2 ᵥ* product ℝ (U.path [t]) := by
    rw [hm,h.2.1,inv_smul_smul₀ F.pos.ne']
  refine F.visits (P.rows A j) (P.rows A (j+1)) (U.path_walk [t]) hx (by simpa only [rows,A.roof] using hr)
    (Admitted.entry U t) (by rw [rows,A.roof]; exact (A.bounds (P.pt (j+1))).1.2.2) ?_
  exact (inv_le_comm₀ F.pos (D.stretch t).pos).mpr (A.bounds (P.pt j)).2.1.1

end Path
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

theorem factor (j d : ℕ) :
    ∃ c ∈ Icc ((D.B⁻¹)^d) (((2:ℝ)⁻¹)^d),
      P.scale (j+d) = P.scale j * c ∧
      Turn (A.Frame (P.pt j)) (A.Frame (P.pt (j+d))) c := by
  induction d with
  | zero =>
    exact ⟨1,by simp,by simp,Route.identity _⟩
  | succ d ih =>
    obtain ⟨c,hc,he,F⟩ := ih
    have G := A.returns (P.edge (j+d))
    have ha := (A.bounds (P.pt (j+d))).2.1
    refine ⟨_,⟨?_,?_⟩,?_,F.comp G⟩
    · rw [pow_succ]
      exact mul_le_mul hc.1 ha.1 (inv_pos.mpr (D.stretch (P.pt j).val.2.2.1).pos).le F.pos.le
    · rw [pow_succ]
      exact mul_le_mul hc.2 ha.2 G.pos.le (by positivity)
    rw [Nat.add_succ,scale,he,mul_assoc]

end Path
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

variable {E : Set (P.rows A 0).Points} {L a k ε R : ℝ}

theorem fill_at (hm : MeasurableSet E) (hl : (P.rows A 0).Layer E)
    (hε : 0 < ε) (hR : 0 < R)
    (hd : ∀ s : ℝ, R < s → 2*ε < (P.rows A 0).area.real ((P.rows A 0).fault E s))
    (d : ℕ) (hL : ((2:ℝ)⁻¹)^d * (2*D.B+1) ≤ L)
    (ha : 4*a ≤ (D.B⁻¹)^d*(ε*δ)) (hk : 2*k ≤ (D.B⁻¹)^d*(ε*δ)) (j : ℕ) :
    (P.rows A (j+d)).Displaced
      (Route.unwrap (P.rows A 0) (P.rows A (j+d)) (P.scale (j+d)) ⁻¹' E)
      L a k (R*P.scale (j+d)) := by
  obtain ⟨c,hc,he,F⟩ := P.factor A j d
  have G := P.from_start A j
  have hσ := A.probability (P.pt j)
  have hB : 0 < D.B := (D.stretch (P.pt j).val.2.2.1).pos
  let Z := Route.unwrap (P.rows A 0) (P.rows A j) (P.scale j) ⁻¹' E
  have hz : Route.unwrap (P.rows A 0) (P.rows A (j+d)) (P.scale (j+d)) ⁻¹' E =
      Route.unwrap (P.rows A j) (P.rows A (j+d)) c ⁻¹' Z := by
    rw [he]
    ext p
    simp only [Z,mem_preimage,Route.compose _ _ _ G F]
  have hδ := A.reg.rich.pos
  rw [hz]
  refine F.filled (P.rows A j) (P.rows A (j+d)) hε (by rw [rows,A.roof]; exact A.lower_roof (P.pt j))
    (by rw [rows,A.roof]; exact (A.bounds (P.pt j)).1.2.2) (P.visits A j)
    (mul_pos hR (P.from_start A (j+d)).pos).le
    ((mul_le_mul_of_nonneg_right hc.2 (by positivity)).trans hL)
    (ha.trans (mul_le_mul_of_nonneg_right hc.1 (by positivity)))
    (hk.trans (mul_le_mul_of_nonneg_right hc.1 (by positivity)))
    (hm.preimage (Route.measurable)) (G.back_layer _ _ hl) ?_
  intro t ht _
  rw [G.fault_mass _ _ E hm]
  apply hd
  rw [lt_inv_mul_iff₀ G.pos,lt_inv_mul_iff₀ F.pos]
  rw [he] at ht
  exact (show c * (P.scale j * R) = R * (P.scale j * c) by ring).trans_lt ht

end Path
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

structure Sizes (D : Settings U.mat) (δ ε : ℝ) where
  d : ℕ
  L : ℝ
  a : ℝ
  k : ℝ
  length : 0 < L
  room : 16*L ≤ δ
  mesh : 0 < a
  short : 2*a ≤ L
  pos : 0 < k
  window : ((2:ℝ)⁻¹)^d * (2*D.B+1) ≤ L
  shift : 4*a ≤ (D.B⁻¹)^d*(ε*δ)
  payoff : 2*k ≤ (D.B⁻¹)^d*(ε*δ)

theorem sizes {ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : Nonempty (Sizes D δ ε) := by
  let L := δ/16
  have hl : 0 < L := by unfold L; positivity
  have hb : 0 < D.B := zero_lt_two.trans_le D.two
  have ht : Tendsto (fun j : ℕ ↦ ((2:ℝ)⁻¹)^j * (2*D.B+1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹)
      (by positivity) (by norm_num)).mul_const (2*D.B+1)
  obtain ⟨d,hd⟩ := (ht.eventually (gt_mem_nhds hl)).exists
  let k := (D.B⁻¹)^d*(ε*δ)/4
  have hk : 0 < k := by unfold k; positivity
  refine ⟨d,L,min (L/2) k,k,hl,by unfold L; linarith,
    lt_min (half_pos hl) hk,?_,hk,hd.le,?_,?_⟩
  · linarith [min_le_left (L/2) k]
  · have := min_le_right (L/2) k
    unfold k at *
    linarith
  unfold k at *
  linarith

end Path
end PMix.Lineage.Atlas
end
