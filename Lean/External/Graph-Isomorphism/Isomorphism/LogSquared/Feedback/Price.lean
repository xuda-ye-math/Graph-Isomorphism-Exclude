module

public import Isomorphism.LogSquared.Feedback.Bound

@[expose] public section

/-!
# Bounding every replay by the same two input parameters

The machine pays for a polynomial in the entire transcript on each
turn. Each reply takes at least one bit on the tape, including an
empty reply. Thus the number of turns is controlled by the same bound.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

universe u
variable {ι : Type u} {N : ι → ℕ} {X : ι → Deck}

abbrev degree (X : ι → Deck) (i : ι) := (X i).d

theorem space_bound
    (raw : Paid N (degree X) (fun i => (X i).body.length))
    (log : Paid N (degree X) (fun i => (tape (X i).log).length)) :
    Paid N (degree X) (fun i => (X i).space) := by
  let c := Paid.const N (degree X)
  have scale := Paid.scale N (degree X)
  have d : Paid N (degree X) (degree X) :=
    scale.mono fun i => (Nat.le_add_right _ 2).trans (Scales.mk _).degree_le_P
  have size : Paid N (degree X) (fun i => (X i).input.length) := by
    simp only [Deck.input,expanded,header,List.length_append,Codec.nat_length]
    exact (scale.add (c 1)).add ((d.add (c 1)).add raw)
  exact (((c 2).mul size).add (c 2)).add log

theorem Machine.price_bound {ok : Deck → Prop} {k : ℕ} (M : Machine ok k)
    {n t : ι → ℕ}
    (space : Paid N (degree X) (fun i => (X i).space))
    (child : Paid N (degree X) n) (initial : Paid N (degree X) t) :
    Paid N (degree X) (fun i => M.fee (X i) (n i) (t i)) := by
  let c := Paid.const N (degree X)
  have count : Paid N (degree X) (fun i => (X i).log.length) := by
    apply space.mono
    exact fun i => (X i).count.trans (Nat.le_add_left _ _)
  have turn := (c M.A).mul (space.pow M.b)
  have more := (c M.B).mul ((((c 3).mul space).add (c 3)).pow M.e)
  have price := (((((c 33).mul space).add (c 23)).add child).add more).add turn
  have loop := (count.mul price).add (c 1)
  exact ((c 1).add initial).add (((c 1).add turn).add (((c 1).add loop).add (c 1)))

end GI.LogSquared.Feedback
end
