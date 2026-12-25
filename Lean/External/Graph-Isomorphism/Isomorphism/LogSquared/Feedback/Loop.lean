module

public import Isomorphism.LogSquared.Feedback.Space

@[expose] public section

/-!
# A loop over exactly the internal calls made by the table routine

After invoking the child, resume at the next occurrence of the
transcript. The loop test sees only the flag of the current turn.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

structure Machine (ok : Deck → Prop) (k : ℕ) where
  turn : Program
  more : Program
  A : ℕ
  b : ℕ
  B : ℕ
  e : ℕ
  step : ∀ (x : Deck) (_ : ok x) (pre rem : Script), pre ++ rem = x.log →
    Charge turn k (x.saved pre) (x.emit pre rem) (A*x.space^b)
  add : ∀ (x : Deck) (pre rem : Script) (q r : Bits), pre ++ (q,r) :: rem = x.log →
    Charge more k (Deck.resumed (x.saved pre) r) (x.saved (pre ++ [(q,r)]))
      (B*(3*x.space+3)^e)

variable {ok : Deck → Prop} {k : ℕ}

theorem machine (ok : Deck → Prop) (k : ℕ) (h : Deck.Available ok) :
    Nonempty (Machine ok k) := by
  obtain ⟨p,A,b,turn⟩ := Transform.program
    (x := fun c : Deck.Cut ok => c.deck.saved c.pre)
    (y := fun c => c.deck.emit c.pre c.rem) (fun e hw => Deck.turn (ok := ok) h e hw)
  obtain ⟨u,B,e,add⟩ := Transform.program
    (x := fun z : Deck × Script × Bits × Bits => Deck.resumed (z.1.saved z.2.1) z.2.2.2)
    (y := fun z => z.1.saved (z.2.1 ++ [z.2.2])) (fun e hw => Deck.advance e hw)
  refine ⟨p k,u k,A,b,B,e,?_,?_⟩
  · intro x hx pre rem he s hs _
    exact (turn k ⟨x,hx,pre,rem,he⟩ s hs).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (x.storage he) b))
  intro x pre rem q r he s hs _
  exact (add k (x,pre,q,r) s hs).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (x.resume_size he) e))

namespace Machine

variable (M : Machine ok k) (child : Program) (x : Deck) (n : ℕ)

def loop : Program :=
  .loop (.top 0) (.seq (invoke k child) (.seq M.more M.turn))

def price := 33*x.space+23+n+M.B*(3*x.space+3)^M.e+M.A*x.space^M.b

theorem replay (hx : ok x) (hc : x.children child k n) (pre rem : Script)
    (h : pre ++ rem = x.log) :
    Charge (M.loop child) k (x.emit pre rem) (false :: x.answer)
      (rem.length * M.price x n + 1) := by
  intro s hs clean
  induction rem generalizing pre with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,Deck.emit])).within
  | cons z rem ih =>
    rcases z with ⟨q,r⟩
    have he : (pre ++ [(q,r)]) ++ rem = x.log := by rw [List.append_assoc]; exact h
    have ask := suspend hs clean (x.saved pre) (hc (q,r) (by rw [← h]; simp))
    have update := M.add x pre rem q r h s hs clean
    have step := M.step x hx _ _ he s hs clean
    have live : Test.eval (s.set 0 (x.emit pre ((q,r)::rem))) (.top 0) = true := by
      simp [Test.eval,Deck.emit]
    apply (RunsTo.loop_step live (ask.seq (update.seq step)) (ih _ he)).mono
    rw [List.length_cons,Nat.succ_mul rem.length]
    have hb := x.storage h
    unfold price
    omega

end Machine

end GI.LogSquared.Feedback
end
