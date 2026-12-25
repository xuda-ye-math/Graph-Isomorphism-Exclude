module

public import GIModel.FullReply
public import GIModel.Cost

@[expose] public section

/-!
# A uniform squared-logarithm degree bound

The factor at degree zero is positive. Promised bounds are never input fields.
-/
namespace GI

def LogSquaredBudget (a b n d : ℕ) :=
  2 ^ (a * (Nat.clog 2 (d + 2))^2) * (n + 2)^b

def FullBound (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
    DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
    FullAnswers p G H input (LogSquaredBudget a b n d)

def UniformLogSquaredFullGI : Prop :=
  ∃ (p : RAM.Program) (a b : ℕ), FullBound p a b

theorem LogSquaredBudget.scale (a b n d : ℕ) :
    LogSquaredBudget a b n d = (Scales.mk d).P ^ a * (n+2)^b := by
  unfold LogSquaredBudget Scales.P Scales.r
  rw [Nat.mul_comm a, pow_mul]

theorem LogSquaredBudget.mono {a b n m d e : ℕ} (hn : n ≤ m) (hd : d ≤ e) :
    LogSquaredBudget a b n d ≤ LogSquaredBudget a b m e :=
  Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.clog_mono_right 2 (Nat.add_le_add_right hd 2)) _)))
    (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) _)

theorem fullBound_iff_rows (p : RAM.Program) (a b : ℕ) :
    FullBound p a b ↔
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
        Presents r G → Presents s H →
        FullAnswers p G H (encodeInput r s) (LogSquaredBudget a b n (actualDegree r s)) := by
  constructor
  · intro h n G H r s hr hs
    obtain ⟨hg,hh⟩ := (actualDegree_le_iff hr hs (actualDegree r s)).mp (le_refl _)
    exact h n _ G H _ hg hh ⟨r,s,hr,hs,rfl⟩
  · rintro h n d G H _ hg hh ⟨r,s,hr,hs,rfl⟩
    obtain ⟨z,hz,c,t,run,out,price⟩ := h n G H r s hr hs
    exact ⟨z,hz,c,t,run,out,price.trans (LogSquaredBudget.mono le_rfl
      ((actualDegree_le_iff hr hs d).mpr ⟨hg,hh⟩))⟩

end GI
