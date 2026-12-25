module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Ground

@[expose] public section

/-!
# Reading a marking on the descended action

Compute one marking for each chosen row. The projected action uses
the scope generators, whereas the locator uses the compressed image
generators. Transfer the action between the two orders explicitly.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open Labelled.Subsets (Place Permit RunsAt)
open GI.Vector.Homogeneous.Terminal
open Primitive.Abelian (Family mark)


structure Point extends Board where
  hb : z.kernel ≤ τ.toPerm.ker
  p : Fin n

namespace Point

variable (u : Point)

abbrev y := u.z.y
abbrev actionOn := u.z.D.descendRows u.τ u.hb
abbrev fixed := u.z.D.descend_ker u.τ u.hb
abbrev M := Row.Enumeration.marks u.z.D u.y.hd u.y.z u.τ u.hb u.p

theorem transferred : u.z.raw.map u.actionOn.toPerm = u.action := by
  rw [Ground.raw,List.map_map]
  apply List.map_congr_left
  intro g _
  apply Equiv.ext
  intro i
  dsimp only [Function.comp_apply,RightAction.toPerm_apply]
  rw [← map_inv]
  exact u.z.D.descend_act u.τ u.hb i _

abbrev markOf (c : Radical.Column u.y.z.base Row.Enumeration.familyExponent) :=
  (c.correct u.actionOn u.fixed u.p u.y.hd).toMarking

def pieces := u.y.z.columns.map u.markOf
abbrev Index := Fin u.pieces.length

theorem length : u.pieces.length = u.y.z.columns.length := List.length_map _

def index (i : u.Index) := Fin.cast u.length i
abbrev item (i : u.Index) := u.y.z.columns.get (u.index i)

def job (i : u.Index) : Affine.Chart.Job :=
  ⟨u.y.d,u.y.hd,u.y.x,u.y.z.base,(u.item i).upper,(u.item i).step⟩

theorem same (aut : Family Row.Enumeration.familyExponent) (i : u.Index) :
    u.pieces.get i = (((u.job i).column (Row.seed 0) aut).correct u.actionOn u.fixed u.p u.y.hd).toMarking := by
  have he := u.y.located aut (u.item i) (List.get_mem _ _)
  have e : u.pieces.get i = u.markOf (u.item i) := by
    unfold pieces
    erw [List.get_eq_getElem,List.getElem_map]
    rfl
  exact e.trans (congrArg u.markOf he)

theorem joined : u.M = Affine.Single.combine u.pieces := by
  unfold M Row.Enumeration.marks Done.marking Combine.marks Affine.Single.combine pieces
  rw [List.foldr_map]

end Point

variable {α β : Type} {Γ : Context α} {u : α → Point}

structure FixedRow (Γ : Context α) (u : α → Point) : Prop
    extends Seen Γ (fun i => (u i).toBoard) where
  start : Num Γ (fun i => (u i).p.val)

namespace FixedRow

variable (k : FixedRow Γ u)

include k

theorem weaken {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    FixedRow Δ (u ∘ e) :=
  ⟨k.toSeen.weaken inc,k.start.pull e inc.port inc.value⟩

theorem transferred :
    PermList Γ (fun i => (u i).y.x.gens.map (u i).actionOn.toPerm) := by
  let y := fun i => (u i).y.x
  let s := fun i => (u i).z.raw
  let ρ := fun i => (u i).actionOn.toPerm
  have hs : PermList Γ (fun i => (s i).map (ρ i)) :=
    Word.congr k.action (fun i => congrArg (Codec.permutation _).list.put (u i).transferred.symm)
  exact Atom.Lift.transfer (fun i => (y i).P.subtype) ρ (fun i => (y i).P.subtype_injective)
    s (fun i => (y i).gens) (fun i => (u i).z.generated) k.data.size k.n k.raw hs k.data.ambient

theorem base : Image.Given Γ (fun i => (u i).y.x) (fun i => (u i).y.z.base) :=
  Affine.base_given (fun i => (u i).y.x) (fun i => (u i).y.z.toState) k.data.size k.profile

theorem codes : Word Γ (fun i => Abelian.Nodes.code ((u i).y.z.columns)
    (fun c => Affine.visible c.upper)) :=
  (Affine.Upper.skip_word k.data.size k.profile).congr
    (fun i => Affine.Upper.skips (u i).y.x.b _ _)

theorem length : Num Γ (fun i => (u i).pieces.length) :=
  (Abelian.Nodes.count (s := fun i => (u i).y.x.b) (fun i => (u i).y.z.columns) (fun i (c : Radical.Column (u i).y.z.base Row.Enumeration.familyExponent) => Affine.visible c.upper)
    k.codes).congr (fun i => (u i).length.symm)

theorem job (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Affine.Chart.Input Γ (fun i => (u i).job (j i)) :=
  ⟨k.data,k.base,
    Abelian.Nodes.atIndex (s := fun i => (u i).y.x.b) (fun i => (u i).y.z.columns) (fun i (c : Radical.Column (u i).y.z.base Row.Enumeration.familyExponent) => Affine.visible c.upper)
      k.codes k.data.size (fun i => (u i).index (j i)) hj⟩

theorem piece (aut : Family Row.Enumeration.familyExponent) (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (u i).y.x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Affine.Single.Marked Γ (fun i => (u i).pieces.get (j i)) g := by
  have m := mark aut (Row.seed 0) (fun i => (u i).job (j i)) (k.job j hj)
    (fun i => (u i).actionOn) (fun i => (u i).fixed) (fun i => (u i).p)
    k.n k.start k.transferred g hg
  exact m.congr (fun i => (u i).same aut (j i))

theorem marking (aut : Family Row.Enumeration.familyExponent) (g : ∀ i, (u i).y.x.P)
    (hg : Scan.Table Γ (fun i => (g i).val)) :
    Affine.Single.Marked Γ (fun i => (u i).M) g := by
  let n := fun i => (u i).pieces.length
  have h := k.weaken (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have blocks := h.piece aut Sigma.snd (Num.finIndex Γ n) (fun z => g z.1) (hg.liftFin n)
  exact (Abelian.Fields.joined (fun i => (u i).pieces) g k.length blocks).congr
    (fun i => (u i).joined)

theorem marked (g : ∀ i, (u i).y.x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Affine.Single.Marked Γ (fun i => (u i).M) g := by
  by_cases hn : Nonempty α
  · obtain ⟨i⟩ := hn
    exact k.marking (fun _ _ => (u i).y.main.aut) g hg
  refine ⟨(Num.const Γ 0).congr (fun i => (hn ⟨i⟩).elim),
    (Num.const Γ 0).congr (fun i => (hn ⟨i⟩).elim),?_,?_,?_⟩ <;>
    exact (Num.const _ 0).congr (fun i => (hn ⟨i.1⟩).elim)

end FixedRow

end GI.Quartic.TableRAM.Lifted.Cover
