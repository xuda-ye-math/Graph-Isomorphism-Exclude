module

public import GIMachine.Graph.Rooted.Pair.Formula
public import GIMachine.Graph.Rooted.Step

@[expose] public section

/-!
# Two literal replies for the initial stage

Both replies have one generator, faithful degree two and an empty
second column. Equality of the two computed degrees selects the
transposition. The other reply contains the identity.
-/

namespace GI.Graph.Rooted.Pair

open GI.RAM.Formula

def swapWire : Bits := (Payload.pairCodec 2 0).list.put [(Equiv.swap 0 1, 1)]
def fixedWire : Bits := (Payload.pairCodec 2 0).list.put [(1, 1)]

def initial (p : Picture) (l r : ℕ) : Bits :=
  if (p.neighbors l).size = (p.neighbors r).size then swapWire else fixedWire

theorem initial_length (p : Picture) (i j : ℕ) : (initial p i j).length ≤ 32 := by
  unfold initial
  split <;> decide

theorem initial_count (p : Picture) (i j : ℕ) :
    field (initial p i j) 0 = 1 := by
  unfold initial
  split <;> decide

theorem initial_image (p : Picture) (l r j : ℕ) (hj : j < 2) :
    Packet.readFirst 2 0 (initial p l r) 0 j =
      if (p.neighbors l).size = (p.neighbors r).size then 1-j else j := by
  have hm : j = 0 ∨ j = 1 := by omega
  unfold initial
  rcases hm with rfl | rfl <;> split <;> decide

theorem initial_word {α : Type} {Γ : Context α} {p : α → Picture} {i j : α → ℕ}
    (hp : Picture.Computable Γ p) (hi : Num Γ i) (hj : Num Γ j) :
    Word Γ (fun x => initial (p x) (i x) (j x)) :=
  Word.iteEq (hp.neighbors hi).size (hp.neighbors hj).size
    (Word.const _ swapWire) (Word.const _ fixedWire)

end GI.Graph.Rooted.Pair
