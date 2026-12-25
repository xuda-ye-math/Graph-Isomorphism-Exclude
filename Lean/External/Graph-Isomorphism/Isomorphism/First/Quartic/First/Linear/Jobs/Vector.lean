module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Response
public import GIReduce.Abelian.Types.Ordinary.Quartic.Relative
public import GIReduce.Bound.Ordinary.TopPrincipal.Packet
public import GIReduce.Vector.Affine.Entries.Number

@[expose] public section

/-!
# One format for comparison, probe and recursive vector jobs

The numbering uses first positions in the ordered point list.
Coordinates are the separating forms supplied by the frame. The
action matrices use the given spanning rows, so neither the module
nor its group is enumerated. The roots describe the kernel of the top.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Vector.Homogeneous GI.Vector.Affine.Frame.VectorPair

variable {d p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)

abbrev cover := N.numberedDomain.ρ.toPerm

def linearRows (f : N.V → N.V) :=
  N.coords.gens.map fun x => record N (f x)

def rowCodec (n w v : ℕ) :=
  (Codec.permutation n).pair ((Codec.permutation v).pair
    ((Codec.permutation w).pair Codec.nat.list.list))

def generator (g : N.G) :=
  (cover N g,A.output g,A.localPart g,linearRows N (N.action.act g))

def vectorBase (measure : ℕ) :=
  let n := Fintype.card P
  Codec.nat.put measure ++ Codec.nat.list.put [p,n,w,v] ++
  Codec.nat.list.put (N.points.map fun a => (N.number a).val) ++
  Codec.nat.list.list.put (linearRows N id) ++
  (rowCodec n w v).list.put (N.gens.map (generator N A)) ++
  (Codec.permutation n).list.put (A.roots.map (cover N))

def vectorWord (measure : ℕ) (x y : N.V) : Bits :=
  vectorBase N A measure ++
    (Codec.nat.list.pair Codec.nat.list).put (record N x,record N y)

theorem vector_pair (measure : ℕ) (a : N.VectorPair) :
    vectorWord N A measure a.source a.target = vectorBase N A measure ++ a.packet := rfl

theorem vector_injective (measure : ℕ) :
    Function.Injective (fun a : N.V × N.V => vectorWord N A measure a.1 a.2) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  change vectorBase N A measure ++ _ = vectorBase N A measure ++ _ at h
  have e := (Codec.nat.list.pair Codec.nat.list).injective (List.append_cancel_left h)
  exact Prod.ext (record_injective N (congrArg Prod.fst e))
    (record_injective N (congrArg Prod.snd e))

def vectorReply (a : N.Raw) := response (cover N) a

theorem vectorReply_injective : Function.Injective (vectorReply N) :=
  response_injective _ N.numberedDomain.faithful

theorem vectorReply_length (a : N.Clipped) :
    (vectorReply N a.data).length ≤
      1 + (Payload.listBound (Fintype.card P) + Payload.permBound (Fintype.card P)) :=
  response_length _ _ (fun z hz => by
    simpa only [Nat.card_eq_fintype_card,pow_two] using a.short z hz)

end GI.Quartic.Large.Linear.Jobs
