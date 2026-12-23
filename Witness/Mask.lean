module
public import Witness.Assembly
public import Katznelson.Hamming
/-! A mask at level d is a periodic binary function on residues modulo
64^d. These are the dyadic cells at every sixth level, in tree order. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset Filter
abbrev Bit := ZMod 2
def width (d : ℕ) : ℕ := 64^d
theorem width_pos (d : ℕ) : 0 < width d := by unfold width; positivity
theorem width_dvd {d h : ℕ} (e : d ≤ h) : width d ∣ width h := pow_dvd_pow _ e
abbrev Cell (d : ℕ) := Fin (width d)
def cell (d i : ℕ) : Cell d := ⟨i % width d, Nat.mod_lt _ (width_pos _)⟩
@[simp] theorem cell_val {d : ℕ} (i : Cell d) : cell d i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem cell_refine {d h : ℕ} (e : d ≤ h) (i : ℕ) : cell d (cell h i).val = cell d i :=
  Fin.ext (Nat.mod_mod_of_dvd _ (width_dvd e))

def AtLevel (f : ℕ → Bit) (d : ℕ) := ∀ i, f (cell d i).val = f i
theorem AtLevel.mono {f : ℕ → Bit} {d h : ℕ} (hf : AtLevel f d) (e : d ≤ h) :
    AtLevel f h := by
  intro i
  rw [← hf (cell h i).val,cell_refine e,hf]

def masks : AddSubgroup (ℕ → Bit) where
  carrier := {f | ∃ d, AtLevel f d}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro f k ⟨d,hd⟩ ⟨h,hh⟩
    refine ⟨max d h,fun i => ?_⟩
    exact congrArg₂ (· + ·) (hd.mono (le_max_left _ _) i) (hh.mono (le_max_right _ _) i)
  neg_mem' := by
    rintro f ⟨d,h⟩
    exact ⟨d,fun i => congrArg Neg.neg (h i)⟩
abbrev Mask := ↥masks
abbrev Word (d : ℕ) := Cell d → Bit
def leaf {d : ℕ} (a : Word d) : Mask :=
  ⟨fun i => a (cell d i), d, fun i => congrArg a (cell_refine le_rfl i)⟩

instance : Countable Mask := by
  let q : (Σ d, Word d) → Mask := fun a => leaf a.2
  have h : Function.Surjective q := by
    intro f
    obtain ⟨d,hd⟩ := f.property
    exact ⟨⟨d,fun i => f.val i.val⟩,Subtype.ext (funext hd)⟩
  exact h.countable

abbrev Path := ∀ d : ℕ, Word d
def price (d : ℕ) : ℝ := (1/2)^d
theorem price_pos (d : ℕ) : 0 < price d := by unfold price; positivity
def charge (a : Bit) (d : ℕ) : ℝ := if a = 0 then 0 else price d
def cost (b : Path) (n : ℕ) : ℝ := ∑ d ∈ range n, ∑ i, charge (b d i) d
def traceAt (b : Path) (n i : ℕ) : Bit := ∑ d ∈ range n, b d (cell d i)

def gauge : Gauge Mask where
  ok f δ := ∀ᶠ h : ℕ in atTop, ∃ b : Path,
    (∀ i, f.val i = traceAt b (h+1) i) ∧ cost b (h+1) ≤ δ
  zero := Eventually.of_forall fun h => ⟨0,by simp [traceAt],by simp [cost,charge]⟩
  mono := by
    intro f a b ha hab
    filter_upwards [ha] with h hh
    obtain ⟨p,hp,hq⟩ := hh
    exact ⟨p,hp,hq.trans hab⟩
  add := by
    intro f k a b hf hk
    filter_upwards [hf,hk] with h hf hk
    obtain ⟨x,hx,hu⟩ := hf
    obtain ⟨y,hy,hv⟩ := hk
    refine ⟨x+y,?_,le_trans ?_ (add_le_add hu hv)⟩
    · intro i
      change f.val i + k.val i = _
      simp [hx,hy,traceAt,sum_add_distrib]
    · unfold cost
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro d _
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      simp only [Pi.add_apply,charge]
      have := price_pos d
      split_ifs <;> grind

def full : Mask := ⟨fun _ => 1,0,fun _ => rfl⟩
end Witness
