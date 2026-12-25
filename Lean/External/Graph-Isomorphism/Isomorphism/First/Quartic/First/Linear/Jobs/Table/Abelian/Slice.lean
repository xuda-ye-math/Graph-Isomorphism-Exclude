module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Inputs
public import GIMachine.First.Affine.Upper.SliceWord

@[expose] public section

/-!
# The common packet at arbitrary row nodes

Every recursion level works with a packet in the same numbering.
This includes rows for which compatibility has not been proved.
For a row orbit the old and new cells are related by a direct
lookup in the ordered orbit, without a compatibility test.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open Affine.Upper (Slice)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

namespace Board

variable (b : Board r a)

abbrev packet := Slice.table b.z.base b.τ b.c
abbrev roster (i : Fin b.n) := OrbitSolver.roster b.z.S b.τ i

def slice (i : Fin b.n) : Board r a where
  z := b.z
  n := (b.roster i).points.length
  τ := (b.roster i).action
  c j k := b.c ((b.roster i).atRow j) ((b.roster i).atRow k)
  small _ _ := b.small _ _

def atPoint (hk : b.z.kernel ≤ b.τ.toPerm.ker) (i : Fin b.n) : Point r a where
  toBoard := b.slice i
  hb := OrbitSolver.kernel b.z.S b.τ hk i
  p := OrbitSolver.first b.z.S b.τ i

end Board

namespace Seen

variable {b : α → Board r a} (h : Seen Γ b)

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

theorem point (hk : ∀ i, (b i).z.kernel ≤ (b i).τ.toPerm.ker)
    (j : ∀ i, Fin (b i).n) (hj : Num Γ (fun i => (j i).val)) :
    FixedRow Γ (fun i => (b i).atPoint (hk i) (j i)) :=
  ⟨h.slice j hj,Num.const Γ 0⟩

end Seen


end GI.Quartic.TableRAM.Primitive.Abelian

