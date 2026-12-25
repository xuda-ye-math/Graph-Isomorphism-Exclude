module

public import Isomorphism.First.Quartic.Ordinary.Order.Width
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# The three counts in an ordinary frame

Read the top from the prescribed endpoint and the upper quotient
from the last reached slice. The mean uses only a ceiling logarithm
and the visible number of slots, including the zero-slot convention.
-/

namespace GI.Quartic.Large.Linear.Engine.Order

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Faithful GI.Faithful.Ordinary

variable {phase : Phase} {α : Type} {Γ : Context α} {x : α → Sample}
    (hx : Given Γ x phase) (F : ∀ i, Frame (x i).j)
    (hgoal : At Γ x (fun i => (F i).goal (x i).hd))

include hx hgoal in
theorem topCount : Num Γ (fun i => (F i).topCount (x i).hd) :=
  logOrder hx hgoal (fun i => (F i).full)

include hx hgoal in
theorem meanCount (hm : Num Γ (fun i => (F i).m)) :
    Num Γ (fun i => (F i).meanCount (x i).hd) := by
  have hb : At Γ x (fun i => Layer.Slice.start (x i).t.J) :=
    First.Quartic.Inflation.Plan.start (J := fun i => (x i).t.J) hx.n hx.relations
  exact Atom.Prime.divide (width hx hb hgoal (fun i => (F i).full)).1 hm

include hx in
theorem upperCount (hlast : At Γ x (fun i => ((F i).route (x i).hd).last)) :
    Num Γ (fun i => (F i).upperCount (x i).hd) :=
  logOrder hx hlast (fun i => ((F i).route (x i).hd).ascending)

end GI.Quartic.Large.Linear.Engine.Order
