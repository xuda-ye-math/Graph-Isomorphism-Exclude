module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.Place
public import GIMachine.First.Restrict.Select
public import GIReduce.Table.Label.FrontierPrice

@[expose] public section

/-!
# A subset table with a bounded cache

A board can refer either to a parent table or to a restricted child
table. Its mask count is computable by doubling under the supplied
bound. The previous row is the only cache retained across iterations.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Subsets

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Terminal
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Label.Frontier

namespace Place

variable (p : Place)

def grid {m : ℕ} (c : Cells p.H m) :=
  (Tables.Packet.matrixCodec p.x.s m).put
    (fun i j => (c i j).map (GeneratorCoset.project p.base.action))

theorem grid_get {m : ℕ} (c : Cells p.H m) (i j : Fin m) :
    Restrict.cell p.x.s m (p.grid c) i.val j.val = p.wire (c i j) := by
  let v := fun a b => (c a b).map (GeneratorCoset.project p.base.action)
  obtain ⟨tail, e⟩ := ((Restrict.skips_cell p.x.s).vector m).suffix v [] i
  rw [List.append_nil] at e
  unfold Restrict.cell grid Tables.Packet.matrixCodec
  rw [e]
  exact (Restrict.skips_cell p.x.s).record _ tail j

end Place

structure Board where
  D : Place
  m : ℕ
  c : Cells D.H m
  U : ℕ
  room : 2 ^ m ≤ U

namespace Board

variable (T : Board)

abbrev State := Cache T.D.H T.m
def memo (z : T.State) := T.D.vector (fun i => z (mask i))
def task := Label.Frontier.solve T.D.S T.D.x.r T.D.x.t T.D.hd T.c
def bound := 2^T.m + 1 + 2^T.m * (T.D.x.s+2)^7

theorem memo_get (z : T.State) (Y : Finset (Fin T.m)) :
    First.Listed.Merge.entry T.D.x.s (T.memo z) (address Y).val = T.D.wire (z Y) := by
  rw [memo,Place.vector_get,address_mask]

theorem memo_length (z : T.State) (hz : ∀ Y, Compact T.D.x.s (z Y)) :
    (T.memo z).length ≤ T.bound :=
  Codec.vector_length_le _ _ _ (fun i =>
    GI.Graph.FirstPlans.Frame.Layers.Primitive.display_length T.D.base _
      (hz (mask i)) (Nat.le_succ _) (Nat.le_add_left _ _))

end Board

structure View {α : Type} (Γ : Context α) (T : α → Board) : Prop
    extends Data Γ (fun i => (T i).D) where
  m : Num Γ (fun i => (T i).m)
  limit : Num Γ (fun i => (T i).U)
  grid : Word Γ (fun i => (T i).D.grid (T i).c)

namespace View

variable {α β : Type} {Γ : Context α} {T : α → Board} (h : View Γ T)

include h

theorem weaken {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    View Δ (fun i => T (e i)) :=
  ⟨h.toData.weaken inc,h.m.pull e inc.port inc.value,h.limit.pull e inc.port inc.value,
    h.grid.pull e inc.port inc.value⟩

theorem count : Num Γ (fun i => 2^(T i).m) :=
  twoPow h.m h.limit (fun i => (T i).room)

theorem bound : Num Γ (fun i => (T i).bound) :=
  (h.count.add (Num.const _ 1)).add (h.count.mul (Cap.fixed_power (h.size.add (Num.const _ 2)) 7))

theorem cell (x y : ∀ i, Fin (T i).m)
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val)) :
    Word Γ (fun i => (T i).D.wire ((T i).c (x i) (y i))) :=
  (Restrict.cell_word h.size h.m h.grid hx hy).congr
    (fun i => (T i).D.grid_get (T i).c (x i) (y i))

theorem lookup {z : ∀ i, (T i).State} (hz : Word Γ (fun i => (T i).memo (z i)))
    (Y : ∀ i, Finset (Fin (T i).m)) (hy : Num Γ (fun i => (address (Y i)).val)) :
    Word Γ (fun i => (T i).D.wire (z i (Y i))) :=
  (First.Listed.Merge.entry_word h.size hz hy).congr (fun i => (T i).memo_get (z i) (Y i))

end View

end GI.Quartic.TableRAM.Primitive.Labelled.Subsets

