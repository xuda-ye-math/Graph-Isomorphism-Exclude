module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Relay
public import Isomorphism.SingleExponential.Auxiliary.Forest.Wire

@[expose] public section

/-!
# Retaining both partitions after restriction to the full current group

Rebasing changes the type of a generator from an ambient element to a
subgroup element. Its numbered action, both support partitions and the
serialized forest remain unchanged.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.Relay

open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest

variable {q : Instance} (x : Frame history q) (S : Set x.K) (hS : TernaryClosed S)
    (m : ℕ) (hm : 0 < m)

theorem same : group (localFrame x S hS m hm) = group x := by
  change (⊤ : Subgroup x.K).map (q.π.comp x.K.subtype) = x.K.map q.π
  rw [← Subgroup.map_map,Subgroup.map_top,Subgroup.subtype_range]

def copy {I : Type} (d : Display x I) : Display (localFrame x S hS m hm) I where
  D := { d.D with
    independent := fun i => by rw [same]; exact d.D.independent i }
  series := by rw [same]; exact d.series

def display : Displayed x → Displayed (localFrame x S hS m hm)
  | .trivial ht => .trivial ⟨fun a b => Subtype.ext (ht.elim a.val b.val)⟩
  | .product pos k d hs e hl hu => .product pos k (copy x S hS m hm d) hs
      (copy x S hS m hm e) hl hu

theorem masks (d : Displayed x) :
    DomainWire.encode (display x S hS m hm d) = DomainWire.encode d := by
  cases d <;> rfl

theorem forest :
    TreeWire.encode (q.onSubgroup x.K S hS m hm) (localFrame x S hS m hm).forest =
      TreeWire.encode q x.forest := rfl

end GI.RAM.Auxiliary.SingleExponential.Adaptive.Relay
