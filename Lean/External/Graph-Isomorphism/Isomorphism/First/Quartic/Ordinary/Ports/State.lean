module

public import Isomorphism.First.Quartic.Ordinary.Ports.Read
public import Isomorphism.First.Quartic.Ordinary.Startup.Program

@[expose] public section

/-!
# The register layout for an ordinary formula

Startup has just placed the scale in register two. On return we
clear that register and the old reply. Replacing register zero
directly saves a second copy of the output.
-/

namespace GI.Quartic.Large.Linear.Engine.Adapter

open GI.RAM GI.RAM.Formula GI.RAM.FrameTable.Promotion

variable {k : ℕ} {s : State} {α : Type} (x : α → Sample) (v y : α → Bits)

def ready (j : α) (s : State) :=
  ((s.set 0 (v j)).set 1 (y j)).set 2 (ones (x j).scale)

theorem inputs (j : α) (hd : s.reg 26 = Codec.nat.put (x j).d) :
    ∀ i : Fin 4, (ready x v y j s).reg (port i) = (context x v y).val i j := by
  intro i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact hd

theorem size (j : α) (fee : ℕ) (hs : (x j).scale ≤ fee) :
    ∀ i : Fin 4, ((context x v y).val i j).length ≤
      1+(x j).d+fee+(v j).length+(y j).length := by
  intro i
  fin_cases i
  · change (v j).length ≤ _
    omega
  · exact Nat.le_add_left _ _
  · change (ones (x j).scale).length ≤ _
    rw [ones_length]
    omega
  · change (Codec.nat.put (x j).d).length ≤ _
    rw [Codec.nat_length]
    omega

theorem free (j : α) (hs : Ports (6+k) s) :
    ∀ i, 32+k ≤ i → (ready x v y j s).reg i = [] := by
  intro i hi
  rw [ready,State.set_other _ (by omega : i ≠ 2),State.set_other _ (by omega : i ≠ 1),
    State.set_other _ (by omega : i ≠ 0)]
  exact hs.2 i (by omega)

theorem release (j : α) (hs : Ports (6+k) s) (out : Bits) :
    RunsTo (.seq (clear 2) (clear 1)) ((ready x v y j s).set 0 out) (s.set 0 out)
      (1+(2*(x j).scale+1)+(2*(y j).length+1)) := by
  rw [ready,State.swap_set _ (by decide : 2 ≠ 0),State.swap_set _ (by decide : 1 ≠ 0),
    State.set_set]
  have a := erase ((s.set 0 out).set 1 (y j)) 2 (by simp [hs.1 2 (by decide)])
    (ones (x j).scale)
  rw [ones_length] at a
  exact a.seq (erase (s.set 0 out) 1 (by simp [hs.1 1 (by decide)]) (y j))

end GI.Quartic.Large.Linear.Engine.Adapter
