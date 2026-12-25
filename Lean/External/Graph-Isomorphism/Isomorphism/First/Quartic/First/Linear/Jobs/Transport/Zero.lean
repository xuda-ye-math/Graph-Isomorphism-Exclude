module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Columns
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Vector
public import GIMachine.Quartic.Elimination.Span
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Dispatching the zero cases of a homogeneous request

The tests use the separating forms of the packet. Two zero vectors
return the compressed original generators and the identity. When only
one vector vanishes, the exact response is the absent tag.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.VectorPair
open scoped Classical

namespace Query

variable (q : Query)

def trivial : Prop := q.x = 0 ∨ q.y = 0

def trivialReply : Bits :=
  vectorReply q.N (GI.Faithful.Ordinary.Frame.Enumeration.Transport.zeroPair q.N q.x q.y).data

theorem toggle :
    q.trivialReply = if q.x = 0 ∧ q.y = 0 then
      vectorReply q.N q.N.everything.data else [false] := by
  classical
  by_cases hx : q.x = 0 <;> by_cases hy : q.y = 0 <;>
    simp only [trivialReply,GI.Faithful.Ordinary.Frame.Enumeration.Transport.zeroPair,
      GI.Vector.Affine.Frame.onePair,hx,hy,↓reduceDIte,↓reduceIte,true_and,false_and,
      GI.Query.run] <;> rfl

end Query

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query}

theorem sourceZero (h : Data Γ X) : Num Γ (fun a => bit ((X a).x = 0)) :=
  GI.RAM.Quartic.Elimination.vanishes (p := fun a => (X a).p) (V := fun a => (X a).N.V)
    (fun a => (X a).N.coords) (fun a => (X a).x) h.source

theorem targetZero (h : Data Γ X) : Num Γ (fun a => bit ((X a).y = 0)) :=
  GI.RAM.Quartic.Elimination.vanishes (p := fun a => (X a).p) (V := fun a => (X a).N.V)
    (fun a => (X a).N.coords) (fun a => (X a).y) h.target

theorem trivial (h : Data Γ X) : Num Γ (fun a => bit (X a).trivial) := by
  apply (bit_not (bit_and (bit_not h.sourceZero) (bit_not h.targetZero))).congr
  intro a
  exact congrArg bit (propext (not_or.symm.not.trans (not_not)))

theorem everything (h : Data Γ X) :
    Word Γ (fun a => vectorReply (X a).N (X a).N.everything.data) := by
  have hg := h.columns.gens.compressed h.degree
  have hi := Scan.Table.identity h.degree
  apply ((Word.bit Γ true).append (Word.append hg hi)).congr
  intro a
  let N := (X a).N
  change true :: ((Codec.permutation (X a).n).list.put (compressGenerators (X a).generators)
    ++ (Codec.permutation (X a).n).put 1) = true ::
    ((Codec.permutation (X a).n).list.put ((N.domain.reduce N.gens).map (cover N)) ++
     (Codec.permutation (X a).n).put (cover N 1))
  have he : compressGenerators (X a).generators = (N.domain.reduce N.gens).map (cover N) :=
    Window.compress_map (cover N) N.numberedDomain.faithful N.domain.member_iff groupMember_spec N.gens
  rw [he,map_one]

theorem trivialReply (h : Data Γ X) : Word Γ (fun a => (X a).trivialReply) := by
  have both := bit_and h.sourceZero h.targetZero
  apply (Word.iteEq both (Num.const Γ 1) h.everything (Word.bit Γ false)).congr
  intro a
  simp only [(X a).toggle,bit_eq]

end Data
end GI.Quartic.Large.Linear.Jobs.Transport
