module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Pieces
public import Isomorphism.First.Alternative.Short.Compress.Visible

@[expose] public section

/-!
# Numbered generators and packed cosets of the restoration call

The ambient list and the relation list are each compressed in the
range of the enlarged action. The top coordinate of every retained
generator is read from its first block, so the top list has exactly
the order of the transmitted cover list.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead

variable (p : Panel)

def packed (l : List p.x.P.hull) :=
  compressWith p.x.enlargement.member (l.map p.x.permutation.rangeRestrict)

theorem top_left (g : p.x.Carrier) (a : Fin p.s) :
    g.val (Fin.castAdd p.n a) = Fin.castAdd p.n (p.x.topAction g a) := by
  simpa only [finSumFinEquiv_apply_left,Sum.map_inl] using
    p.x.action_eval g (Sum.inl a)

namespace Known

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel} (h : Known Γ p)
include h

theorem width : Num Γ (fun i => (p i).s + (p i).n) :=
  h.topDegree.add h.marks

theorem compressed (l : ∀ i, List (p i).x.P.hull)
    (hl : PermList Γ (fun i => (l i).map (p i).x.permutation)) :
    PermList Γ (fun i => ((p i).packed (l i)).map (p i).x.Carrier.subtype) :=
  Word.congr (hl.compressed h.width) fun i =>
    congrArg (Codec.permutation _).list.put (FourLists.compress (p i).x.enlargement (l i))

theorem kernels :
    PermList Γ (fun i => (p i).x.kernelGens.map (p i).x.Carrier.subtype) :=
  h.compressed _ h.pieces

theorem ambient :
    PermList Γ (fun i => (p i).x.enlargement.cover.generators.map (p i).x.Carrier.subtype) :=
  h.compressed _ h.complete

theorem top_ambient :
    PermList Γ (fun i => (p i).x.enlargement.cover.generators.map (p i).x.topAction) :=
  Atom.Pointwise.left_list (m := fun i => (p i).n)
    (fun i => (p i).x.enlargement.cover.generators)
    (fun i => (p i).x.topAction) (fun i => (p i).x.Carrier.subtype)
    h.topDegree h.marks h.ambient (fun i => (p i).top_left)

theorem packed (l : ∀ i, List (p i).x.P.hull)
    (hl : PermList Γ (fun i => (l i).map (p i).x.permutation))
    (z : ∀ i, GeneratorCoset (p i).x.P.hull)
    (hz : Word Γ (fun i => Pullback.coset (p i).x.permutation (z i))) :
    Word Γ (fun i => Pullback.coset (p i).x.Carrier.subtype
      ((p i).x.enlargement.pack (Adjust.enlarge (l i) (z i)))) := by
  obtain ⟨hg,hr⟩ := Pullback.parts (fun i => (p i).x.permutation) z h.width hz
  have hcat : PermList Γ (fun i => ((z i).generators ++ l i).map (p i).x.permutation) :=
    Word.congr (hg.append hl) fun _ => congrArg (Codec.permutation _).list.put
      (List.map_append.symm)
  exact Word.append (h.compressed _ hcat) hr

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

