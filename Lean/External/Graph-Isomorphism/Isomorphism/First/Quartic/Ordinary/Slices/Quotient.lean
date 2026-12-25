module

public import Isomorphism.First.Quartic.Ordinary.Slices.Frame
public import Isomorphism.First.Quartic.Ordinary.Slices.Pure
public import Isomorphism.First.Quartic.Ordinary.Order.Frame
public import Isomorphism.First.Quartic.First.Linear.Size.Formula

@[expose] public section

/-!
# Constructing the ordinary quotient size test

The known last slice supplies the upper count and the enlarged
question. The prescribed endpoint supplies the top count. The mean
uses the width up to this endpoint and the transmitted slot count.
-/

namespace GI.Quartic.Large.Linear.Engine.Slices

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful

variable {α : Type} {Γ : Context α} {x : α → Sample} {F : ∀ i, Ordinary.Frame (x i).j}
    (hx : Given Γ x phase) (he : ∀ i, Entry (F i)) (hF : Word Γ (fun i => shortWord (F i)))
    (hl : At Γ x (fun i => ((F i).route (x i).hd).last))

include hx he hF hl

theorem packet : Word Γ (fun i => Linear.Size.packet (F i) (x i).hd) := by
  have hg := goal hx he hF
  have ht := Order.topCount hx F hg
  have hm := Order.meanCount hx F hg (count hF)
  have hu := Order.upperCount hx F hl
  exact ht.put.append (hm.put.append (hu.put.append (question hx F hl)))

theorem marked (c : Ordinary.Rules) :
    Word Γ (fun i => Linear.mark (F i) (x i).hd c) := by
  apply (Linear.Size.decide_word c hx.degree (packet hx he hF hl)).congr
  exact fun i => Linear.Size.decide_correct c (x i).hd (F i)

end GI.Quartic.Large.Linear.Engine.Slices
