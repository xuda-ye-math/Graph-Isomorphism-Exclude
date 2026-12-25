module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Joined
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Nodes

@[expose] public section

/-!
# Recovering the indexed radical columns

For an endpoint retained in the profile, the original locator
reconstructs its column. A restart discarded all earlier columns,
so this applies to every position in the final list.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ}

structure Row (r : Rates) (a : ℕ) where
  y : Source r a
  n : ℕ
  τ : RightAction y.x.P (Fin n)
  hb : y.z.base.group ≤ τ.toPerm.ker
  p : Fin n

namespace Row

variable (u : Row r a)

abbrev markOf (c : Radical.Column u.y.z.base a) :=
  (c.correct u.τ u.hb u.p u.y.hd).toMarking

def pieces := u.y.z.columns.map u.markOf
abbrev Index := Fin u.pieces.length
abbrev marking := u.y.z.marking u.y.hd u.τ u.hb u.p

theorem length : u.pieces.length = u.y.z.columns.length := List.length_map _

def index (i : u.Index) := Fin.cast u.length i
abbrev item (i : u.Index) := u.y.z.columns.get (u.index i)

def job (i : u.Index) : Affine.Chart.Job :=
  ⟨u.y.d,u.y.hd,u.y.x,u.y.z.base,(u.item i).upper,(u.item i).step⟩

theorem same (aut : Family a) (i : u.Index) :
    u.pieces.get i = (((u.job i).column r aut).correct u.τ u.hb u.p u.y.hd).toMarking := by
  have he := u.y.located aut (u.item i) (List.get_mem _ _)
  have e : u.pieces.get i = u.markOf (u.item i) := by
    unfold pieces
    erw [List.get_eq_getElem,List.getElem_map]
    rfl
  exact e.trans (congrArg u.markOf he)

theorem joined : u.marking = Affine.Single.combine u.pieces := by
  unfold marking Done.marking Combine.marks Affine.Single.combine pieces
  rw [List.foldr_map]

end Row

variable {α β : Type} {Γ : Context α} {u : α → Row r a}

structure Rows (Γ : Context α) (u : α → Row r a) : Prop extends Given Γ (fun i => (u i).y) where
  count : Num Γ (fun i => (u i).n)
  start : Num Γ (fun i => (u i).p.val)
  action : PermList Γ (fun i => (u i).y.x.gens.map (u i).τ.toPerm)

namespace Rows

variable (k : Rows Γ u)

include k

theorem weaken {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Rows Δ (u ∘ e) :=
  ⟨k.toGiven.weaken inc,k.count.pull e inc.port inc.value,k.start.pull e inc.port inc.value,
    Word.pull k.action e inc.port inc.value⟩

theorem codes : Word Γ (fun i => Nodes.code ((u i).y.z.columns)
    (fun c => Affine.visible c.upper)) :=
  (Affine.Upper.skip_word k.data.size k.profile).congr
    (fun i => Affine.Upper.skips (u i).y.x.b _ _)

theorem length : Num Γ (fun i => (u i).pieces.length) :=
  (Nodes.count (s := fun i => (u i).y.x.b) (fun i => (u i).y.z.columns) (fun i (c : Radical.Column (u i).y.z.base a) => Affine.visible c.upper)
    k.codes).congr (fun i => (u i).length.symm)

theorem job (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Affine.Chart.Input Γ (fun i => (u i).job (j i)) :=
  ⟨k.data,k.toGiven.base,
    Nodes.atIndex (s := fun i => (u i).y.x.b) (fun i => (u i).y.z.columns) (fun i (c : Radical.Column (u i).y.z.base a) => Affine.visible c.upper)
      k.codes k.data.size (fun i => (u i).index (j i)) hj⟩

theorem piece (aut : Family a) (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (u i).y.x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Affine.Single.Marked Γ (fun i => (u i).pieces.get (j i)) g := by
  have m := mark aut r (fun i => (u i).job (j i)) (k.job j hj)
    (fun i => (u i).τ) (fun i => (u i).hb) (fun i => (u i).p)
    k.count k.start k.action g hg
  exact m.congr (fun i => (u i).same aut (j i))

theorem marking (aut : Family a) (g : ∀ i, (u i).y.x.P)
    (hg : Scan.Table Γ (fun i => (g i).val)) :
    Affine.Single.Marked Γ (fun i => (u i).marking) g := by
  let n := fun i => (u i).pieces.length
  have h := k.weaken (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have blocks := h.piece aut Sigma.snd (Num.finIndex Γ n) (fun z => g z.1) (hg.liftFin n)
  exact (Fields.joined (fun i => (u i).pieces) g k.length blocks).congr
    (fun i => (u i).joined)

end Rows

end GI.Quartic.TableRAM.Primitive.Abelian

