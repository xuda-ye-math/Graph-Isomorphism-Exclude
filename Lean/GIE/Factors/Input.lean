module

public import GIE.Simple.Elements
public import GIE.Simple.Natural
public import GIMachine.First.Direct.Coordinate.Number

@[expose] public section

/-! # Specializing the simultaneous action to a single trivial row -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}
open GI.RAM.First.Affine.Chart
open GIE.Tuples (Tuple rename)
variable {u : α → ℕ}
open GI.Tables GI.Tables.Fixed.Joint GI.Tables.Label GI.Tables.Label.Columns
open GI.RAM.First.Direct.Coordinate

theorem single_batch {B : α → Type} [∀ i, Group (B i)]
    (a : ∀ i, B i →* Perm (Fin (m i))) (l : ∀ i, List (B i))
    (s : ∀ i, RightAction (B i) (Fin 1)) (hm : Num Γ m)
    (w : PermList Γ (fun i => (l i).map (a i))) :
    Scan.Batch Γ (fun i => (l i).map ((a i).prod (s i).toPerm)) := by
  let n i := (l i).length
  let f (i : α) (g : B i) := ((a i).prod (s i).toPerm) g
  have hl : Num Γ n := w.count.congr fun _ => List.length_map _
  have t := mapped_entry l (fun i => a i) w hm
  have v : Scan.Record (Γ.bindFin n) (fun z => f z.1 ((l z.1).get z.2)) := by
    refine ⟨t,?_⟩
    apply Word.congr (Scan.Table.identity (Num.const (Γ.bindFin n) 1))
    intro i
    exact congrArg (Codec.permutation _).put (Subsingleton.elim _ _)
  have d := Restrict.flatMap_word (l := l) (f := fun i g =>
    (Tables.Packet.columnCodec (m i) 1).put (f i g)) hl v.word
  apply Word.congr (hl.put.append d)
  intro i
  simp only [Codec.list,List.length_map,List.flatMap_map]
  rfl

theorem single (q : Gap) (h : ¬q.comm) :
    (q.product h).job.orbits.count = 1 :=
  Nat.le_antisymm (q.product h).job.orbits.count_le
    ((q.product h).job.orbits.count_pos le_rfl)

theorem fromPiece {z : ∀ i, Cover (Fin (n i))}
    (p : ∀ i, Piece (z i)) (t : Piece.Given p Γ) :
    Direct.Given Γ (fun i => (p i).job) := by
  let f i := (z i).group.subtype
  let s i := (p i).job.source
  refine ⟨t.cover.degree,.const Γ 1,?_,?_,?_,fun i => Nat.le_antisymm
    (p i).job.orbits.count_le ((p i).job.orbits.count_pos le_rfl)⟩
  · exact single_batch f (fun i => (p i).job.base.gens) s t.cover.degree
      (Piece.reduced t.cover (fun i => (z i).generators) t.cover.gens)
  · exact single_batch f (fun i => (p i).job.factor.upper) s t.cover.degree
      (Piece.reduced t.cover (fun i => (p i).gens) t.upper)
  · exact single_batch f (fun i => (p i).job.factor.lower) s t.cover.degree
      (Piece.reduced t.cover (fun i => (z i).relations) t.cover.relations)

theorem job (w : Given Γ e) (h : ∀ i, ¬(e i).comm) :
    Direct.Given Γ (fun i => ((e i).product (h i)).job) :=
  fromPiece (fun i => (e i).product (h i)) ⟨w.low,w.upper⟩

end GIE.Descent.Gap
