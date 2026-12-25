module

public import GIE.Backend.Dispatch
public import GIE.Machine.Vector

@[expose] public section

/-! # Paying for all cells in an induced table and the subsequent call -/

noncomputable section
namespace GIE

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.Faithful GI.LogSquared Machine

namespace Acting
variable {G : Type} [Group G] {n v t : ℕ} (D : Acting G v t)

def header :=
  Codec.nat.put t ++ Codec.nat.put v ++
    (Codec.permutation v).list.put (D.gens.map D.embedding) ++
    (Codec.permutation v).list.put []

def tableHeader (c : Cells G n) :=
  D.header ++ ([true,false] ++ Codec.nat.put n ++
    (Codec.permutation n).list.put (D.gens.map c.rows.toPerm))

def cell (c : Cells G n) (i j : Fin n) := (c.get i j).map (GeneratorCoset.project D.embedding)

theorem before_table (c : Cells G n) :
    (D.table c).question.before = D.tableHeader c ++
      (((Payload.cosetCodec v).option.vector n).vector n).put (D.cell c) := by
  change Explicit.input t D.cover (Explicit.Request.table _ _ _ _) = _
  simp only [Explicit.input,Explicit.body,Explicit.images,D.cover_gens,D.image_list,D.pack_number,
    tableHeader,header,List.append_assoc]
  rfl

variable {α : Type} {Γ : Context α} {v t n : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

theorem header_word (D : ∀ i, Acting (G i) (v i) (t i))
    (ht : Num Γ t) (hv : Num Γ v)
    (hg : PermList Γ (fun i => (D i).gens.map (D i).embedding)) :
    Word Γ (fun i => (D i).header) :=
  ((ht.put.append hv.put).append hg).append (PermList.empty v)

theorem tableHeader_word (D : ∀ i, Acting (G i) (v i) (t i)) (c : ∀ i, Cells (G i) (n i))
    (hu : Word Γ (fun i => (D i).header)) (hn : Num Γ n)
    (ha : PermList Γ (fun i => (D i).gens.map (c i).rows.toPerm)) :
    Word Γ (fun i => (D i).tableHeader (c i)) :=
  hu.append (((Word.const _ [true,false]).append hn.put).append ha)

end Acting

abbrev Pairs {ι : Type*} (n : ι → ℕ) := Positions fun z : Positions n => n z.1

theorem Backend.Tables.array {l k : ℕ} (S : Backend.Tables l) {ι : Type*}
    {x : ι → Bits} {G : ι → Type} [∀ i, Group (G i)]
    {v t n : ι → ℕ} (D : ∀ i, Acting (G i) (v i) (t i)) (c : ∀ i, Cells (G i) (n i))
    (h : k ≤ l) (hm : Count x n) (hh : Transform x (fun i => (D i).tableHeader (c i)))
    (hc : Routine (k+7) (fun z : Pairs n => t z.1.1)
      (indexed (indexed x n) (fun z => n z.1))
      (fun z => Solvable.reply (D z.1.1).embedding ((c z.1.1).get z.1.2 z.2))) :
    Routine k t x (fun i => Solvable.reply (D i).embedding
      (((D i).table (c i)).result S).answer) := by
  refine Routine.trans ?_ (S.dispatch (fun i => (D i).table (c i)) h)
  refine Routine.congr ?_ (fun i => ((D i).before_table (c i)).symm)
  refine Routine.prepend ?_ hh
  refine Routine.vector (fun i => (Payload.cosetCodec (v i)).option.vector (n i))
    (fun i => (D i).cell (c i)) hm ?_
  refine Routine.vector (m := fun z : Positions n => n z.1)
    (fun z => (Payload.cosetCodec (v z.1)).option)
    (fun z => (D z.1).cell (c z.1) z.2) ?_ hc
  intro α Γ e a
  exact hm (fun i => (e i).1) (readNat a).2

end GIE
