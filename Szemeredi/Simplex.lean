module

public import Szemeredi.Threshold
public import Mathlib.Tactic.FieldSimp

/-! # The affine minorant argument of Appendix A -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Szemeredi.Simplex
universe u v

/-- An edge is indexed by the omitted part and its k vertices. -/
abbrev Edge (k n : ℕ) := Fin (k+1) × (Fin k → Fin n)

structure Graph (k : ℕ) where
  n : ℕ
  hn : 0 < n
  edges : Finset (Edge k n)

variable {k : ℕ} (H : Graph k)

def face (x : Fin (k+1) → Fin H.n) (i : Fin (k+1)) : Edge k H.n :=
  (i, x ∘ i.succAbove)

def simplices : Finset (Fin (k+1) → Fin H.n) := by
  classical
  exact Finset.univ.filter (fun x => ∀ i, face H x i ∈ H.edges)

def covers (D : Finset (Edge k H.n)) : Prop :=
  ∀ x ∈ simplices H, ∃ i, face H x i ∈ D

def costs : Set ℕ := {a | ∃ D, covers H D ∧ D.card = a}

theorem feasible : H.n ^ k ∈ costs H := by
  classical
  let e : (Fin k → Fin H.n) ↪ Edge k H.n :=
    ⟨fun y => (0,y),fun _ _ he => congrArg Prod.snd he⟩
  refine ⟨Finset.univ.map e, fun x _ => ⟨0,?_⟩,?_⟩
  · exact Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
  · simp

/-- Allowing superfluous deletions of absent edges does not change the minimum. -/
def d := (sInf (costs H) : ℕ) / ((H.n : ℝ) ^ k)
def t := ((simplices H).card : ℝ) / ((H.n : ℝ) ^ (k+1))

theorem d_nonneg : 0 ≤ d H := by unfold d; positivity
theorem t_nonneg : 0 ≤ t H := by unfold t; positivity

theorem d_le : d H ≤ 1 := by
  have hn := H.hn
  unfold d
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Nat.sInf_le (feasible H))

def unitGraph (k : ℕ) : Graph k := by
  classical
  exact ⟨1,one_pos,Finset.univ⟩

theorem unit_cost (k : ℕ) : d (unitGraph k) = 1 := by
  classical
  refine le_antisymm (d_le _) ?_
  have h : 1 ≤ sInf (costs (unitGraph k)) := by
    obtain ⟨D,hD,hc⟩ := Nat.sInf_mem (show (costs (unitGraph k)).Nonempty from ⟨_,feasible _⟩)
    let x : Fin (k+1) → Fin (unitGraph k).n := fun _ => ⟨0,by simp [unitGraph]⟩
    obtain ⟨i,hi⟩ := hD x (by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => Finset.mem_univ _⟩)
    rw [← hc]
    exact Finset.card_pos.mpr ⟨_,hi⟩
  unfold d
  rw [show (unitGraph k).n = 1 from rfl,Nat.cast_one,one_pow,div_one]
  exact_mod_cast h

def removal (k : ℕ) (u : ℝ) : ℝ := sInf {z | ∃ H : Graph k, u ≤ d H ∧ t H = z}

def lines (k : ℕ) (v : ℝ) : Set ℝ :=
  {z | ∃ a : ℝ, 0 ≤ a ∧ ∃ b : ℝ, (∀ H : Graph k, a * d H + b ≤ t H) ∧ a*v + b = z}

def envelope (k : ℕ) (v : ℝ) := sSup (lines k v)

theorem bounded {v : ℝ} (hv : v ≤ 1) : BddAbove (lines k v) := by
  refine ⟨t (unitGraph k), ?_⟩
  rintro _ ⟨a,ha,b,h,rfl⟩
  specialize h (unitGraph k)
  rw [unit_cost] at h
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hv ha) _).trans h

theorem removal_nonneg {v : ℝ} (hv : v ≤ 1) : 0 ≤ removal k v := by
  apply le_csInf (show {z | ∃ H : Graph k, v ≤ d H ∧ t H = z}.Nonempty from
    ⟨_,unitGraph k,hv.trans (unit_cost k).ge,rfl⟩)
  rintro _ ⟨H,_,rfl⟩
  exact t_nonneg H

theorem basic_bound {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    δ / (2-δ) * removal k (δ/2) ≤ envelope k δ := by
  have he : 0 < 1 - δ / 2 := by linarith
  let R := removal k (δ/2)
  have hR : 0 ≤ R := removal_nonneg (by linarith)
  let a := R / (1 - δ / 2)
  have ha : 0 ≤ a := div_nonneg hR he.le
  apply le_csSup (bounded hd')
  refine ⟨a,ha,-(a*(δ/2)),?_,?_⟩
  · intro T
    by_cases h : δ/2 ≤ d T
    · have hu : R ≤ t T := by
        apply csInf_le _ (show t T ∈ {z | ∃ H : Graph k, δ/2 ≤ d H ∧ t H = z} from
          ⟨T,h,rfl⟩)
        refine ⟨0,?_⟩
        rintro _ ⟨F,_,rfl⟩
        exact t_nonneg _
      have heq : a * (1 - δ / 2) = R := div_mul_cancel₀ _ he.ne'
      nlinarith [mul_le_mul_of_nonneg_left (d_le T) ha]
    · linarith [mul_le_mul_of_nonneg_left (not_le.mp h).le ha, t_nonneg T]
  · have h2 : 0 < 2 - δ := by linarith
    change a*δ + -(a*(δ/2)) = δ / (2-δ) * R
    unfold a
    rw [show 1 - δ/2 = (2-δ)/2 by ring]
    field_simp
    ring

end Szemeredi.Simplex
