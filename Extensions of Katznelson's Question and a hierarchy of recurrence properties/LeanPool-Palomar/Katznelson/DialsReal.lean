module
public import Katznelson.Stage

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Stage
open Spin

variable {m n : ℕ} {κ : ℝ} {O : Outer m κ} (A : Stage O n)

def Q : ℕ := Fintype.card A.H.V

theorem q_pos : 0 < (A.Q : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A.H.V)

theorem q_kills (l : Fin A.M) (j : ℤ) : (j * A.Q) • A.gen l = 0 := by
  have he : (A.Q : ℤ) • A.gen = 0 := by
    rw [natCast_zsmul]; exact card_nsmul_eq_zero
  have hk : (A.Q : ℤ) • A.gen l = 0 := congrFun he l
  rw [mul_smul,hk,smul_zero]

def panel (v : Fin A.M → ℝ) : A.H.Frame where
  v := fun b l => slot (v l * A.Q) b • A.gen l
  w := fun b l => wt (v l * A.Q) b
  bounds := fun _ _ => clamp_mem _
  cover := fun _ => (wt_peak _).2

def axis (i : Fin n) (l : Fin A.M) :=
  ((A.onto l (A.H.push i l)).choose : ℝ) / A.Q

theorem panel_push (i : Fin n) (v : Fin A.M → ℝ) :
    A.H.Main (A.panel v) (A.panel (v + A.axis i)) i := by
  intro b
  constructor <;> funext l
  · let j := (A.onto l (A.H.push i l)).choose
    have he : (v + A.axis i) l * A.Q - bias b = v l * A.Q - bias b + (j:ℝ) := by
      rw [Pi.add_apply,add_mul,axis,div_mul_cancel₀ _ A.q_pos.ne']
      unfold j; ring
    simp only [panel,slot]
    rw [he,round_add_intCast,add_smul,Pi.add_apply]
    exact congrArg (_ + ·) (A.onto l (A.H.push i l)).choose_spec
  let j := (A.onto l (A.H.push i l)).choose
  have he : (v + A.axis i) l * A.Q - v l * A.Q - (j:ℝ) = 0 := by
    rw [Pi.add_apply,add_mul,axis,div_mul_cancel₀ _ A.q_pos.ne']
    unfold j; ring
  have hh := wt_change (v l * A.Q) ((v + A.axis i) l * A.Q) b j
  rw [he,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh

def image (x : (Fin A.M → ℝ) × Speakers n) : Spin :=
  A.f (A.panel x.1, fun i => x.2 i * O.S.P)

theorem image_push (v : Fin A.M → ℝ) (w : Speakers n) (i : Fin n)
    (u : Speakers n) (hu : ∀ j, |u j * O.S.P - (lead (some i) j : ℝ)| ≤ O.S.ν) :
    dist (A.image ((v,w)+(A.axis i,u))) (twist m 1 * A.image (v,w)) ≤ κ := by
  have he : Play O A.H (A.panel v,fun j => w j * O.S.P)
      (A.panel (v + A.axis i),fun j => (w+u) j * O.S.P) (some i) := by
    refine ⟨A.panel_push _ _,fun j => ⟨0,?_⟩⟩
    simpa [add_mul] using hu j
  simpa [image,mult] using A.bound _ _ _ he

theorem image_small : SmallReset A.image κ := by
  intro l x u hu
  have he : Play O A.H (A.panel x.1,fun j => x.2 j * O.S.P)
      (A.panel (x.1+u),fun j => x.2 j * O.S.P) none := by
    refine ⟨⟨l,fun b r hr => ?_⟩,fun j => ⟨0,?_⟩⟩
    · simp [panel, hu r (by simpa using hr), Rows.Coupled,Rows.grain]
      positivity
    simp [lead,O.S.hn.le]
  simpa [image,mult] using A.bound _ _ _ he

end Katznelson.FiniteRotation.Stage
end
