module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Legend
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Square

@[expose] public section

/-!
# Building the parent table in row-major order

Every ordered pair of parents is evaluated, including the diagonal
and multiple occurrences of the same child question. The raw grid
returned by the square loop is already in the table matrix codec.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Graph.FirstPlans.Frame.Layers (header packet columns)

variable {α : Type} {Γ : Context α} {k : ℕ} {r : Rates}
  {M : ∀ d, 5 ≤ d → PrimitiveService r d k}

namespace Session.Board

variable {x : Session} (b : x.Board) (hd : 5 ≤ x.d) (U : PrimitiveService x.r x.d k)
    (h : 2 ≤ b.n)

abbrev task (i j : Fin (b.arity h)) : x.Plan :=
  (b.parent h).resolve x.R i j b.cell x.t ((by decide : 1 ≤ 5).trans hd)
    b.bounded (b.primitive h i) U

theorem inside (i j : Fin (b.arity h)) (w : x.Request) (hw : x.used (b.task hd U h i j) w) :
    x.used (b.stage hd U h) w := by
  rw [used,stage,Layer.advance,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]
  exact List.mem_flatMap.mpr ⟨(i,j), Layer.pairs_mem _ _, hw⟩

theorem scripts :
    ((List.finRange (b.arity h)).product (List.finRange (b.arity h))).flatMap
      (fun ij => x.visible (b.task hd U h ij.1 ij.2)) = x.visible (b.stage hd U h) := by
  rw [visible,stage,Layer.advance,Query.requests_bind,Query.requests,List.append_nil,
    Collect.requests,List.flatMap_assoc]
  rfl

theorem encoded :
    header x.R (b.upper h) ++ Batch.packed
      (fun i => Batch.packed fun j => x.result (b.task hd U h i j)) =
    (packet x.R (b.upper h) ((b.stage hd U h).run x.f)).encode := by
  let z := (b.stage hd U h).run x.f
  have eq (i j : Fin (b.arity h)) : (b.task hd U h i j).run x.f = z i j :=
    ((b.parent h).advance_apply x.R b.cell x.t ((by decide : 1 ≤ 5).trans hd)
      b.bounded (b.primitive h) U x.f i j).symm
  simp only [result,eq]
  let f := fun i j => (z i j).map (GeneratorCoset.project x.R.action)
  let c := (Payload.cosetCodec x.s).option
  change header x.R (b.upper h) ++ Batch.packed
    (fun i => Batch.packed fun j => c.put (f i j)) = (packet x.R (b.upper h) z).encode
  have eqRow (i : Fin (b.arity h)) : Batch.packed (fun j => c.put (f i j)) =
      (c.vector (b.arity h)).put (f i) := Batch.packed_codec c (f i)
  simp only [eqRow]
  rw [Batch.packed_codec (c.vector (b.arity h)) f]
  simp only [packet, Tables.Packet.encode, header, First.Request.header, List.append_assoc]
  rw [← List.append_assoc (Codec.nat.put (Graph.FirstPlans.Frame.Layers.columns x.R (b.upper h)).length)]
  rfl

end Session.Board

def CellRuns (M : ∀ d, 5 ≤ d → PrimitiveService r d k) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Session) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k),
    (∀ i, (x i).r = r) → (∀ i, HEq (U i) (M (x i).d (hd i))) →
    Header Γ x → ∀ b : ∀ i, (x i).Board, Word Γ (fun i => (b i).word) →
    ∀ h : ∀ i, 2 ≤ (b i).n, ∀ j l : ∀ i, Fin ((b i).arity (h i)),
    Num Γ (fun i => (j i).val) → Num Γ (fun i => (l i).val) →
    let p := fun i => (b i).task (hd i) (U i) (h i) (j i) (l i)
    Ready Γ x p → Executes Γ x p

theorem CellRuns.stage (run : CellRuns M) : StageRuns M := by
  intro α Γ x hd U rate actual data b input h p live
  let q := fun i => (b i).task (hd i) (U i) (h i)
  let l := fun i j z => (x i).visible (q i j z)
  let u := fun i j z => (x i).result (q i j z)
  have cell : Batch.Pairs Γ l u := by
    intro β Δ f addr he j z hj hz
    let inc : Inclusion Γ Δ f := ⟨addr,he⟩
    have port := (live.weaken inc).restrict (fun i => (x (f i)).used (q (f i) (j i) (z i)))
      (fun i => (b (f i)).inside _ _ _ _ _)
    exact run (fun i => x (f i)) (fun i => hd (f i)) (fun i => U (f i))
      (fun i => rate (f i)) (fun i => actual (f i)) (data.weaken inc)
      (fun i => b (f i)) (input.pull f addr he) (fun i => h (f i)) j z hj hz port
  have m := Session.Board.count h input
  have col := Session.Board.induced h input
  have raw := Plays.square m cell
  apply Plays.congr (u := fun i => header (x i).R ((b i).upper (h i)) ++
    Batch.packed (fun j => Batch.packed (u i j)))
    (Plays.finish raw (fun f grid => (col.reindex f).append grid))
  · exact fun i => (b i).scripts _ _ _
  · exact fun i => (b i).encoded _ _ _

theorem CellRuns.computes (run : CellRuns M)
    (correct : ∀ d hd, (M d hd).Correct) (price : ∀ d hd, (M d hd).Priced) :
    Computes (fun d hd => (M d hd).reduction ((by decide : 1 ≤ 5).trans hd)) :=
  reduction M price (StageRuns.transitive (CellRuns.stage run) correct)

end GI.Quartic.TableRAM

