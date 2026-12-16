module
public import Katznelson.DepthTransfer
public import Katznelson.OrbitBack

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {i : ℕ} {x y z : G ⧸ Γ}
abbrev Stream := ℕ → UnitAddCircle
abbrev Joint (Γ : Subgroup G) := (G ⧸ Γ) × Stream

theorem base (x y : G ⧸ Γ) : Rel Γ 0 x y := by
  intro a b _ _
  apply Subgroup.le_topologicalClosure
  simp

theorem finish (hΓ : IsClosed (Γ : Set G))
    (hc : (⊤ : Subgroup G).lowerCentralSeries i = ⊥)
    (h : Rel Γ i x y) : x = y := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  have he := h a b rfl rfl
  rw [depth,hc,sup_bot_eq] at he
  exact QuotientGroup.eq.mpr (Γ.topologicalClosure_minimal le_rfl hΓ he)

def step (α : UnitAddCircle) (a : Stream) : Stream
  | 0 => a 0 + α
  | j+1 => a (j+1) + a j

def joint (g : G) (α : UnitAddCircle) (x : Joint Γ) : Joint Γ :=
  (g • x.1,step α x.2)

theorem joint_cont (g : G) (α : UnitAddCircle) :
    Continuous (joint (Γ := Γ) g α) := by
  apply Continuous.prodMk (continuous_const_smul g |>.comp continuous_fst)
  apply continuous_pi
  rintro (_|i) <;> simp only [step] <;> fun_prop

variable {g : G} {α : UnitAddCircle} {u v : Joint Γ}

omit [TopologicalSpace G] [IsTopologicalGroup G]

theorem run_fst (u : Joint Γ) (t : ℕ) :
    ((joint g α)^[t] u).1 = g^t • u.1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply',joint,pow_succ',mul_smul]
    exact congrArg (g • ·) ih

theorem run_stream (u : Joint Γ) (t : ℕ) :
    ((joint g α)^[t] u).2 = (step α)^[t] u.2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply',iterate_succ_apply',joint]
    exact congrArg (step α) ih

theorem first (a : Stream) (t : ℕ) : (step α)^[t] a 0 = a 0 + t • α := by
  induction t with
  | zero => simp
  | succ t ih => rw [iterate_succ_apply',step,ih,add_assoc,succ_nsmul]

end Katznelson.Steps
end
