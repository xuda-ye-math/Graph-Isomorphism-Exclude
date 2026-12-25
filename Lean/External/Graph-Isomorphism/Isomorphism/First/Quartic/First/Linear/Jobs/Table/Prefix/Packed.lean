module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Lift
public import GIMachine.First.Direct.Extension.Stabilizer

@[expose] public section

/-!
# Numbering a joint presentation

The action on a pair uses the prescribed disjoint sum. Compress its
generators only after packing both columns. Unpacking the resulting
list recovers the projection of precisely the retained elements.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Preimage

open GI.Tables.Fixed.Joint

structure Link where
  d : ℕ
  s : ℕ
  n : ℕ
  G : Type
  H : Type
  P : Type
  [group : Group G]
  [acting : Group H]
  [ext : Group P]
  R : Numbered d s G
  S : Scope R H
  E : Joint.Extension d H P
  points : RightAction P (Fin n)

attribute [instance] Link.group Link.acting Link.ext

namespace Link

variable (x : Link)

abbrev J := x.E.joint x.points
abbrev U := x.E.scope x.points x.S
abbrev D := x.E.projection x.points x.S
abbrev first := x.S.base.action.comp (x.E.project x.points)
abbrev second : x.J →* Perm x.n := (x.E.labels x.points).group.subtype.comp (x.E.auxiliary x.points)
abbrev pair := x.first.prod x.second
abbrev keys := x.E.gens.map fun g => (x.S.base.action (x.E.first g),x.points.toPerm g)

theorem packs (g : x.J) :
    x.D.base.action g = Factor.encodeColumn x.s x.n (x.pair g) := by
  let z := x.pair g
  change finSumFinEquiv.permCongr (Equiv.Perm.sumCongr z.1 z.2) =
    Factor.encodeColumn x.s x.n z
  apply Equiv.ext
  intro i
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective i
  cases y with
  | inl p =>
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    exact (Factor.left z p).symm
  | inr p =>
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    exact (Factor.right z p).symm

theorem order : x.keys.map (Factor.encodeColumn x.s x.n) = x.U.gens.map x.U.raw.action := by
  change x.keys.map _ = (x.E.gens.map (x.E.send x.points)).map x.D.base.action
  rw [keys,List.map_map,List.map_map]
  apply List.map_congr_left
  intro g _
  exact (x.packs (x.E.send x.points g)).symm

theorem raw :
    (x.D.base.gens.map x.pair).map (Factor.encodeColumn x.s x.n) =
      x.D.base.gens.map x.D.base.action := by
  erw [List.map_map]
  exact List.map_congr_left (fun g _ => (x.packs g).symm)

end Link

variable {α : Type} {Γ : Context α} {x : α → Link}

structure Known (Γ : Context α) (x : α → Link) : Prop where
  size : Num Γ (fun i => (x i).s)
  degree : Num Γ (fun i => (x i).n)
  keys : Scan.Batch Γ (fun i => (x i).keys)

variable (k : Known Γ x)
include k

theorem Known.base :
    PermList Γ (fun i => (x i).D.base.gens.map (x i).D.base.action) := by
  have h : PermList Γ (fun i => (x i).U.gens.map (x i).U.raw.action) :=
    Word.congr (Factor.pack_list k.size k.degree k.keys)
      fun i => congrArg (Codec.permutation _).list.put (x i).order
  apply Word.congr (h.compressed (k.size.add k.degree))
  exact fun i => congrArg (Codec.permutation _).list.put
    (Fibers.compress_map (x i).U.raw (x i).U.gens).symm

theorem Known.columns : Scan.Batch Γ (fun i => (x i).D.base.gens.map (x i).pair) := by
  apply Factor.unpack_list k.size k.degree
  exact Word.congr k.base fun i => congrArg (Codec.permutation _).list.put (x i).raw.symm

theorem Known.projected : PermList Γ (fun i => (x i).D.base.gens.map (x i).first) := by
  apply Word.congr (First.Direct.Extension.left k.size k.degree k.columns)
  intro i
  apply congrArg (Codec.permutation _).list.put
  dsimp only
  erw [List.map_map]
  rfl

theorem Known.seen : Seen Γ (fun i => (x i).D) := by
  refine ⟨k.size.add k.degree,k.size,?_⟩
  exact First.Direct.Extension.paired (fun i => (x i).D.base.gens)
    (fun i => (x i).D.base.action) (fun i => (x i).first)
    (k.size.add k.degree) k.size k.base k.projected

end Preimage
end GI.Quartic.TableRAM.Primitive

