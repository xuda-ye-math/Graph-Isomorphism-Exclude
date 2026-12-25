module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Ground

@[expose] public section

/-!
# Restriction to an ordered row orbit in the covering presentation
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open Labelled.Subsets (Place Permit RunsAt)
open GI.Vector.Homogeneous.Terminal

open Affine.Upper (Slice)

variable {α : Type} {Γ : Context α}

theorem Seen.cell {b : α → Board} (h : Seen Γ b) (j k : ∀ i, Fin (b i).n)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (b i).z.place.wire ((b i).c (j i) (k i))) :=
  (Restrict.cell_word h.home.size h.n h.grid hj hk).congr
    (fun i => (b i).z.place.grid_get (b i).c _ _)

namespace Board

variable (b : Board)

abbrev roster (i : Fin b.n) := Label.Orbit.roster b.z.S b.τ i

def slice (i : Fin b.n) : Board where
  z := b.z
  n := (b.roster i).points.length
  τ := (b.roster i).action
  c j k := b.c ((b.roster i).atRow j) ((b.roster i).atRow k)
  small _ _ := b.small _ _

end Board

namespace Seen

variable {b : α → Board} (h : Seen Γ b)

theorem ofPacket (k : Ready Γ (fun i => (b i).z))
    (w : Word Γ (fun i => (b i).packet.encode)) : Seen Γ b := by
  let p := fun i => (b i).packet
  let l := fun i => (b i).z.base.gens.map ((b i).z.base.action.prod (b i).τ.toPerm)
  have hs : Scan.Batch Γ l := Restrict.columns_word (t := p) w
  have hn := Restrict.rows_num (t := p) w
  refine ⟨k,hn,?_,Restrict.matrix_word (t := p) w⟩
  apply Word.congr (First.Direct.Extension.right k.home.size hn hs)
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact List.map_map

include h

theorem columns : Scan.Batch Γ (fun i => (b i).packet.body.1) :=
  First.Direct.Extension.paired (fun i => (b i).z.base.gens) (fun i => (b i).z.base.action)
    (fun i => (b i).τ.toPerm) h.home.size h.n h.home.gens h.action

theorem packet : Word Γ (fun i => (b i).packet.encode) :=
  h.home.size.put.append (h.n.put.append (Word.append h.columns h.grid))

theorem slice (j : ∀ i, Fin (b i).n) (hj : Num Γ (fun i => (j i).val)) :
    Seen Γ (fun i => (b i).slice (j i)) := by
  let u := fun i => Slice.ofCells (b i).z.base (b i).τ (b i).c (j i)
  exact ofPacket h.toReady ((Slice.word (y := u) h.packet hj).congr
    (fun i => Slice.output_eq (b i).z.base (b i).τ (b i).c (j i)))

end Seen


end GI.Quartic.TableRAM.Lifted.Cover
