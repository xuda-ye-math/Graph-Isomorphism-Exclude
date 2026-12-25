module

public import GIMachine.First.Quartic.LabelStack.Scan
public import GIMachine.First.Quartic.LabelScheme.Profile

@[expose] public section

/-!
# Repeated header and continuation words

A child receives two framed fields and a raw rectangle. The parent
remembers a high-side template for a grouping and just the ambient
presentation for a refinement.
-/

namespace GI.RAM.First.Quartic.LabelStack

open Labels Formula

def template (header plan : Bits) := Labels.frame header ++ Labels.frame plan

def groupSaved (header high group : Bits) := false :: pair (template header high) group

def refineSaved (ambient : Bits) := true :: ambient

theorem template_append (h p t : Bits) : template h p ++ t = pair h (pair p t) :=
  List.append_assoc ..

theorem template_length (h p : Bits) :
    (template h p).length = 2*h.length + 2*p.length + 2 := by
  rw [template,List.length_append,frame_length,frame_length]
  omega

section

variable {α : Type} {Γ : Context α} {s h p r : α → Bits}

theorem template_word (hh : Word Γ h) (hp : Word Γ p) :
    Word Γ (fun i => template (h i) (p i)) :=
  (hh.length.put.append hh).append (hp.length.put.append hp)

theorem done_word (hs : Word Γ s) :
    Word Γ (fun i => (Jump.done (s i)).word) :=
  (Word.const _ [false,true,false,false]).append hs

theorem restart_word (hh : Word Γ h) (hr : Word Γ r) :
    Word Γ (fun i => (Jump.tail (start (h i ++ r i))).word) :=
  (Word.const _ [false,true,true,true,false,false]).append (hh.append hr)

end

end GI.RAM.First.Quartic.LabelStack
