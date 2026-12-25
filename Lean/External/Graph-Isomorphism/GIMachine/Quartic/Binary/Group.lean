module

public import GIMachine.Quartic.Binary.Division
public import GIMachine.Quartic.Solvable.Multiplicative.Power

@[expose] public section

/-!
# Group powers with binary exponents

The accumulator is the power indexed by the processed high part.
Each step squares it and, if needed, multiplies by the original
element. The group word bound applies to every temporary power.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {H : α → Type} [∀ a, Group (H a)]
    {encode : ∀ a, H a → Bits}

def Inversion (Γ : Context α) (H : α → Type) [∀ a, Group (H a)]
    (encode : ∀ a, H a → Bits) : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ b, H (e b), Word Δ (fun b => encode (e b) (x b)) →
      Word Δ (fun b => encode (e b) (x b)⁻¹)

theorem Data.powerBinary (D : Data Γ H encode) (x : ∀ a, H a) {k : α → ℕ}
    (hx : Word Γ (fun a => encode a (x a))) (hk : Word Γ (fun a => Binary.code (k a))) :
    Word Γ (fun a => encode a (x a ^ k a)) := by
  let n := fun a => (k a).size
  let t := fun a i => x a ^ Binary.high (k a) (n a) i
  let v := fun a i => encode a (t a i)
  have hn : Num Γ n := Binary.width hk
  obtain ⟨B,hB,small⟩ := D.size
  have h : Word Γ (fun a => v a (n a)) := by
    refine Word.iterateFin (v := v) ?_ hn ?_ hB (fun _ _ _ => small _ _)
    · apply D.one.congr
      intro a
      unfold v t
      rw [Binary.high_zero (show (k a).size ≤ n a from le_rfl),pow_zero]
    · let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
      have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
      let u := fun z : Σ a, Fin (n a) => t z.1 z.2.val
      have prev : Word Δ (fun z => encode z.1 (u z)) := Word.input Δ none
      have sq := D.mul inc u u prev prev
      have nxt := D.mul inc (fun z => u z * u z) (fun z => x z.1) sq (hx.weaken inc)
      have i := (hn.liftFin n).sub ((Num.finIndex Γ n).add (Num.const _ 1))
      have b := (Binary.digit (hk.liftFin n) i).pull (Δ := Δ) id some (fun _ _ => rfl)
      apply (Word.iteEq b (Num.const _ 0) sq nxt).congr
      intro z
      dsimp only [v,u,t,id_eq]
      rw [Binary.high_succ _ z.2.isLt,two_mul,pow_add,pow_add]
      rcases Nat.mod_two_eq_zero_or_one (k z.1 / 2^(n z.1-(z.2.val+1))) with e | e <;>
        simp only [e,ite_true,one_ne_zero,ite_false,pow_zero,pow_one,mul_one]
  exact h.congr fun a => by simp only [v,t,Binary.high_last]

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
