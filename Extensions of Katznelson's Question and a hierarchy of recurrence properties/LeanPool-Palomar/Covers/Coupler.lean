module
public import Covers.Robust
public import Covers.Across
public import Covers.Shield

/-! Extending the finite array to the two countable panels, blanking absent channels. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion
open Routing Gears Gears.UnitAt Belief.Law

variable {S : Set Profile} {t : ℕ} {r : Specs}

def plug (v : Socket) (h : v.1 ≤ t) : Plug t := ⟨Routing.slot h,v.2⟩

theorem plug_inj {v w : Socket} {h : v.1 ≤ t} {k : w.1 ≤ t}
    (e : plug v h = plug w k) : v = w :=
  congrArg (fun c : Plug t => (⟨c.1.val,c.2⟩ : Socket)) e

def uses (p : S) (t : ℕ) (b : Bool) (v : Socket) :=
  v.1 ≤ t ∧ p.val (ask v.1) ≠ b

def patch (p : S) (t : ℕ) (f : Plug t → Bud) : Gates := by
  classical
  exact fun b v => if h : uses p t b v then f (plug v h.1) else Bud.blank

theorem patch_cont (p : S) (t : ℕ) : Continuous (patch p t) := by
  apply continuous_pi
  intro b
  apply continuous_pi
  intro v
  by_cases h : uses p t b v
  · simp only [patch,dite_eq_left h]
    exact continuous_apply _
  simp only [patch,dite_eq_right h]
  exact continuous_const

def assemble (p : S) (t : ℕ) (c : Settings × (Plug t → Bud)) : Raw := (c.1,patch p t c.2)
theorem assemble_cont (p : S) (t : ℕ) : Continuous (assemble p t) :=
  continuous_fst.prodMk ((patch_cont p t).comp continuous_snd)

theorem assembly (p : S) (t : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ (l : Torus) (x y : Bud) (s : Coin) (f g : Plug t → Bud),
    dist x y < d → (∀ c, dist (f c) (g c) < d) →
    dist (assemble p t ((l,x,s),f)) (assemble p t ((l,y,s),g)) < ε := by
  obtain ⟨d,hd,h⟩ := mod_cont (assemble_cont p t) ε he
  refine ⟨d,hd,fun l x y s f g h1 h2 => h ?_⟩
  rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,dist_self,dist_self]
  exact max_lt (max_lt hd (max_lt h1 hd)) ((dist_pi_lt_iff hd).mpr h2)

end Katznelson.Stages
end
