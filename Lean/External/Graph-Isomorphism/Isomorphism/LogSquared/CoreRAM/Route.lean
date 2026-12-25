module

public import Isomorphism.LogSquared.CoreRAM.Program
public import Isomorphism.LogSquared.CoreRAM.Block

@[expose] public section

/-!
# Dispatch from the actual relative vector word

A leading true bit returns the zero-case answer. A false bit is
followed by the cyclic-or-split result. An unordered packet needs
no ordering certificate if one vector vanishes.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.RAM.First.Image
open GI.Quartic.Large.Linear.Jobs
open GI.Quartic.Large.Linear.Jobs.VectorRAM
open scoped _root_.Classical

def route (x : Transport.Query) : Bits :=
  if x.trivial then true :: x.trivialReply else false :: Core.code x x.A.findCore

variable {α : Type} {Γ : Context α} {x : α → Transport.Query}

theorem visible (main : GI.CFSG)
    (large : ∀ i, 5 ≤ (x i).d) (ordered : ∀ i, ¬(x i).trivial → (x i).N.points.Nodup)
    (hd : Num Γ (fun i => (x i).d)) (hp : Num Γ (fun i => (Scales.mk (x i).d).P))
    (hw : Word Γ (fun i => (x i).word)) : Word Γ (fun i => route (x i)) := by
  have data := Transport.Data.of_word (X := x) hw
  let P := fun i => (x i).trivial
  refine cases_word (P := P) data.trivial ?_ ?_
  · let f := @Subtype.val α P
    apply ((Word.bit _ true).append (data.trivialReply.reindex f)).congr
    intro i
    rw [route,ite_eq_left (show (x i.val).trivial from i.property)]
    rfl
  · let f := @Subtype.val α (fun i => ¬P i)
    have pkt : Packet (Γ.reindex f) (fun i => x (f i)) :=
      ⟨fun i => large (f i),fun i => i.property,fun i => ordered (f i) i.property,
        hd.reindex f,hp.reindex f,hw.reindex f⟩
    apply ((Word.bit _ false).append (pkt.run main)).congr
    intro i
    rw [route,ite_eq_right (show ¬(x i.val).trivial from i.property)]
    rfl

universe u
theorem dispatch {ι : Type u} (main : GI.CFSG) (q : ι → Transport.Query)
    (large : ∀ i, 5 ≤ (q i).d) (ordered : ∀ i, ¬(q i).trivial → (q i).N.points.Nodup) :
    Block (fun i => (q i).d) (fun i => (q i).word) (fun i => route (q i)) := by
  apply compile
  intro α Γ e hw
  have h := readNat (n := fun i => (Scales.mk (q (e i)).d).P)
    (x := fun i => header (q (e i)).d (q (e i)).word) hw
  have g := readNat (n := fun i => (q (e i)).d) (x := fun i => (q (e i)).word) h.2
  exact visible (x := fun i => q (e i)) main (fun i => large (e i))
    (fun i => ordered (e i)) g.1 h.1 g.2

end GI.LogSquared.CoreRAM
end
