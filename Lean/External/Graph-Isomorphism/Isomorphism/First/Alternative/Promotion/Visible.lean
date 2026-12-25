module

public import Isomorphism.First.Alternative.Register.Initial
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Terminal promotion on numbered permutations

A block projection is obtained by restricting each kernel generator
to its own block. The two compressed lists are exactly the numbered
generators of the enlarged kernel and cover. The original cosets
keep their wire representation, as does every correct reply.
-/

namespace GI.RAM.FrameTable.Promotion

open GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)

def kernel := t.gens.map x.cover.group.subtype
def ambient (x : Faithful.Input d) := x.cover.generators.map x.cover.group.subtype
def blocks := t.allGens.map t.extended.subtype

def column (a : Fin t.m) :=
  (Service.fullList t.K t.gens t.generated).map fun g => ((t.single a g).val,g.val.val)

theorem pointwise (a : Fin t.m) (g : t.K) :
    Clips t.cell a g.val.val (t.single a g).val := by
  intro z
  change ((Pi.mulSingle a g : Fin t.m → t.K) (t.cell z)).val.val z = _
  by_cases h : t.cell z = a
  · rw [ite_eq_left h,h,Pi.mulSingle_eq_same]
  rw [ite_eq_right h,Pi.mulSingle_eq_of_ne h]
  rfl

theorem represents (a : Fin t.m) : Represents t.cell a (kernel t) [] (column t a) := by
  have hk : kernel t = (Service.fullList t.K t.gens t.generated).map (fun g => g.val.val) := by
    rw [kernel,Service.fullList]
    exact (congrArg (List.map x.cover.group.subtype)
      (Service.liftList_map t.K t.gens t.generated.le)).symm.trans (List.map_map ..)
  rw [hk]
  refine ⟨column t a,[],?_,.nil,(List.append_nil _).symm⟩
  unfold column
  induction Service.fullList t.K t.gens t.generated with
  | nil => exact .nil
  | cons g gs ih => exact .cons (.root (pointwise t a g)) ih

theorem columns :
    (List.ofFn (column t)).flatMap (fun row => row.map Prod.fst) = blocks t := by
  simp only [List.ofFn_eq_map,List.flatMap_map,blocks,Terminal.allGens,List.map_flatMap,
    Terminal.singleGens,Function.comp_def,column,List.map_map]
  rfl

theorem shorten (s : List t.extended) :
    compressGenerators (s.map t.extended.subtype) = (t.shorten s).map t.extended.subtype :=
  Window.compress_map _ t.extended.subtype_injective t.member_spec groupMember_spec s

theorem kernel_eq : compressGenerators (blocks t) = roots t.frame := shorten t t.allGens

theorem ambient_eq :
    compressGenerators (blocks t ++ ambient x) =
      t.promote.cover.generators.map t.promote.cover.group.subtype := by
  have he : t.raw.map t.extended.subtype = blocks t ++ ambient x := by
    rw [Terminal.raw,List.map_append,List.map_map]
    rfl
  rw [← he,shorten]
  rfl

def cosets (x : Faithful.Input d) : Bits :=
  ((Payload.cosetCodec x.degree).pair (Payload.cosetCodec x.degree)).put x.payload.data.2.2

theorem payload :
    t.promote.payload.encode = Codec.nat.put x.degree ++
      ((Codec.permutation x.degree).list.put (compressGenerators (blocks t ++ ambient x)) ++
      false :: cosets x) := by
  rw [ambient_eq]
  have he (g : GeneratorCoset x.cover.group) :
      (g.project t.embed).project t.extended.subtype = g.project x.cover.group.subtype := by
    simp only [GeneratorCoset.project,List.map_map]
    rfl
  change Codec.nat.put x.degree ++
    ((Codec.permutation x.degree).list.put (t.shorten t.raw |>.map t.extended.subtype) ++
    false :: (((Payload.cosetCodec x.degree).pair (Payload.cosetCodec x.degree)).put
      ((x.left.project t.embed).project t.extended.subtype,
        (x.right.project t.embed).project t.extended.subtype))) = _
  rw [he,he]
  rfl

theorem recover_word (r : t.promote.Reply) (h : t.promote.Good r) :
    x.encodeReply (t.recover r) = t.promote.encodeReply r := by
  cases r with
  | none => rfl
  | some g =>
    have he : (t.pull g).project x.cover.group.subtype = g.project t.extended.subtype := by
      have hm := congrArg (GeneratorCoset.project t.extended.subtype) (t.pull_project g h)
      simp only [GeneratorCoset.project,List.map_map] at hm
      exact hm
    change (Payload.cosetCodec x.degree).option.put
      (some ((t.pull g).project x.cover.group.subtype)) = _
    rw [he]
    rfl

theorem recover_run (r : t.promote.Reply) (h : t.promote.Good r)
    (s : State) (hi : s.reg 0 = t.promote.encodeReply r) :
    RunsTo .skip s (s.set 0 (x.encodeReply (t.recover r))) 1 := by
  rw [recover_word t r h,s.set_eq hi]
  exact (Executes.skip s).within

end GI.RAM.FrameTable.Promotion
