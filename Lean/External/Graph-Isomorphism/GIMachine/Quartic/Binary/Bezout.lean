module

public import GIMachine.Quartic.Binary.EuclidWord

@[expose] public section

/-!
# Bézout combinations of visible commuting elements

Twice the bit length of the first operand suffices. The result is
the gcd and the exact group element selected by Nat.gcdA and Nat.gcdB,
with no register for the signed Bézout coefficients.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula GI.RAM.Quartic GI.RAM.Quartic.Binary.Euclid

variable {α : Type} {Γ : Context α} {H : α → Type} [∀ a, Group (H a)]
    {encode : ∀ a, H a → Bits}

theorem Data.combineBinary (D : Data Γ H encode) (inv : Inversion Γ H encode)
    (x y : ∀ a, H a) {m n : α → ℕ}
    (hx : Word Γ (fun a => encode a (x a))) (hy : Word Γ (fun a => encode a (y a)))
    (hm : Word Γ (fun a => Binary.code (m a))) (hn : Word Γ (fun a => Binary.code (n a)))
    (hc : ∀ a, Commute (x a) (y a)) :
    Word Γ (fun a => Binary.code (Nat.gcd (m a) (n a))) ∧
    Word Γ (fun a => encode a (x a ^ Nat.gcdA (m a) (n a) * y a ^ Nat.gcdB (m a) (n a))) := by
  let s : ∀ a, Row (H a) := fun a => ⟨m a,n a,x a,y a⟩
  let r := fun a => Binary.Euclid.step^[2*(m a).size] (s a)
  have hs : Word Γ (fun a => rowWord (encode a) (s a)) :=
    Labels.writePair hm (Labels.writePair hn (Labels.writePair hx hy))
  have out := D.row_run (fun {β} {Δ} {e} => inv (β := β) (Δ := Δ) (e := e)) s hs
    ((Num.const Γ 2).mul (Binary.width hm))
  obtain ⟨_,g,_,u⟩ := row_read r out
  have h := fun a => Binary.Euclid.correct (m a) (n a) (x a) (y a) (hc a)
  exact ⟨g.congr (fun a => congrArg Binary.code (h a).1),
    u.congr (fun a => congrArg (encode a) (h a).2)⟩

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
