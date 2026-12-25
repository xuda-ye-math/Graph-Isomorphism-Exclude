module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.One
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Square
public import GIMachine.First.Restrict.Select

@[expose] public section

/-!
# Wire format for the restored orbit grid

Use the full ambient action for all entries. Unlike the projected
table, displaying this matrix needs no composition bound on the
ambient group. Projection is performed only after restoration.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Layers

def matrix {m n : ℕ} {G : Type} [Group G] (u : G →* Perm m)
    (M : Fin n → Fin n → Option (GeneratorCoset G)) :=
  (Tables.Packet.matrixCodec m n).put fun i j => (M i j).map (GeneratorCoset.project u)

theorem matrix_packed {m n : ℕ} {G : Type} [Group G] (u : G →* Perm m)
    (M : Fin n → Fin n → Option (GeneratorCoset G)) :
    Batch.packed (fun i => Batch.packed (fun j => Solvable.reply u (M i j))) = matrix u M := by
  let c := (Payload.cosetCodec m).option
  let f := fun i j => (M i j).map (GeneratorCoset.project u)
  change Batch.packed (fun i => Batch.packed (fun j => c.put (f i j))) =
    (c.vector n |>.vector n).put f
  have e (i : Fin n) : Batch.packed (fun j => c.put (f i j)) = (c.vector n).put (f i) :=
    Batch.packed_codec c (f i)
  simp only [e]
  exact Batch.packed_codec (c.vector n) f

theorem matrix_cell {α : Type} {Γ : Formula.Context α} {m n : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)] (v : ∀ i, G i →* Perm (m i))
    (M : ∀ i, Fin (n i) → Fin (n i) → Option (GeneratorCoset (G i)))
    (hm : Num Γ m) (hn : Num Γ n) (h : Word Γ (fun i => matrix (v i) (M i)))
    (a b : ∀ i, Fin (n i)) (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => Solvable.reply (v i) (M i (a i) (b i))) :=
  (First.Restrict.cell_word hm hn h ha hb).congr fun i =>
    First.Restrict.cell_eq ⟨m i,n i,[],fun x y =>
      (M i x y).map (GeneratorCoset.project (v i))⟩ (a i) (b i)

namespace Source

variable (u : Source) (f : u.Answers)

abbrev entries := u.grid.run f
abbrev gridWord := matrix (Jobs.cover u.N) (u.entries f)

theorem grid_requests : u.grid.requests f = (u.w.orbitPairs u.s.gamma).flatMap
    (fun z => (u.entryQuery z.1 z.2).requests f) := by
  dsimp only [grid,Elementary.Task.runOrbitEntries,Query.requests,
    GI.Vector.Affine.Job.Seed.runOrbitEntries]
  rw [Query.requests_bind,Query.requests,List.append_nil,Tables.Collect.requests]
  rfl

variable (a b : u.Orbit)

theorem grid_at : u.entries f a b = (u.entryQuery a b).run f := by
  dsimp only [entries,grid,Elementary.Task.runOrbitEntries,Query.run]
  exact u.w.runOrbitEntries_eq u.s.gamma u.task.leaf.simple u.hn u.task.leaf.size
    u.positions u.support u.s.a.S.tables u.s.a.S.models.aut f a b

theorem entry_clean (hf : u.clean f u.grid) : u.clean f (u.entryQuery a b) := by
  intro z hz
  apply hf z
  rw [u.grid_requests]
  exact List.mem_flatMap.mpr ⟨(a,b),u.w.orbitPairs_mem u.s.gamma a b,hz⟩

theorem grid_trace :
    ((List.finRange u.L.count).product (List.finRange u.L.count)).flatMap
      (fun z => u.trace f (u.entryQuery z.1 z.2)) = u.trace f u.grid := by
  unfold trace
  rw [u.grid_requests,List.map_flatMap]
  rfl

theorem grid_answer :
    Batch.packed (fun i => Batch.packed (fun j =>
      Solvable.reply (Jobs.cover u.N) ((u.entryQuery i j).run f))) = u.gridWord f := by
  rw [gridWord,← matrix_packed]
  simp only [grid_at]

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

