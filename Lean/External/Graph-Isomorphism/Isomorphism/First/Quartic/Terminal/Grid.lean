module

public import Isomorphism.First.Quartic.Terminal.Gather
public import GIMachine.First.Quartic.Terminal.Digits
public import GIReduce.Table.Label.FrontierPrice

@[expose] public section

/-!
# Wire format for a bounded subset table

The input contains the ambient and subgroup generators, the matrix on
clusters and a unary reserve for the mask array. A cache row contains
one optional coset for each target subset, in the order of its address.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal

open GI.RAM GI.RAM.First GI.RAM.First.Labels GI.RAM.First.Quartic.Terminal
open GI.RAM.Formula GI.Tables GI.Tables.Label.Frontier

def vector (D : Domain) {m : ℕ} (c : Fin m → Answer D.H) :=
  ((Faithful.Payload.cosetCodec D.B.p).option.vector m).put
    (fun i => (c i).map (GeneratorCoset.project D.S.base.action))

def grid (D : Domain) {m : ℕ} (c : Cells D.H m) :=
  (Packet.matrixCodec D.B.p m).put
    (fun i j => (c i j).map (GeneratorCoset.project D.S.base.action))

theorem vector_eq (D : Domain) {m : ℕ} (c : Fin m → Answer D.H) :
    vector D c = Codec.nat.put m ++ (List.finRange m).flatMap (fun i => D.wire (c i)) := by
  simp only [vector,Domain.wire,answer,Codec.vector,Codec.via,Codec.list,List.ofFn_eq_map,
    List.length_map,List.length_finRange,List.flatMap_map]

theorem grid_eq (D : Domain) {m : ℕ} (c : Cells D.H m) :
    grid D c = Codec.nat.put m ++ (List.finRange m).flatMap (fun i => vector D (c i)) := by
  simp only [grid,vector,Packet.matrixCodec,Codec.vector,Codec.via,Codec.list,List.ofFn_eq_map,
    List.length_map,List.length_finRange,List.flatMap_map]

theorem vector_get (D : Domain) {m : ℕ} (c : Fin m → Answer D.H) (i : Fin m) :
    First.Listed.Merge.entry D.B.p (vector D c) i.val = D.wire (c i) := by
  let v := fun j => (c j).map (GeneratorCoset.project D.S.base.action)
  have h := (Restrict.skips_cell D.B.p).record v [] i
  rw [List.append_nil] at h
  exact h

theorem grid_get (D : Domain) {m : ℕ} (c : Cells D.H m) (i j : Fin m) :
    Restrict.cell D.B.p m (grid D c) i.val j.val = D.wire (c i j) := by
  let v := fun a b => (c a b).map (GeneratorCoset.project D.S.base.action)
  obtain ⟨tail, e⟩ := ((Restrict.skips_cell D.B.p).vector m).suffix v [] i
  rw [List.append_nil] at e
  unfold Restrict.cell grid Packet.matrixCodec
  rw [e]
  exact (Restrict.skips_cell D.B.p).record _ tail j

structure Board where
  D : Domain
  m : ℕ
  W : ℕ
  room : 2^m ≤ W
  c : Cells D.H m
  small : SmallCells D.B.p c

namespace Board

variable (T : Board)

def base := pair T.D.header (Codec.nat.put T.m ++ (Codec.nat.put T.W ++ grid T.D T.c))

def memo (z : Cache T.D.H T.m) := vector T.D (fun i => z (mask i))

theorem memo_get (z : Cache T.D.H T.m) (Y : Finset (Fin T.m)) :
    First.Listed.Merge.entry T.D.B.p (T.memo z) (address Y).val = T.D.wire (z Y) := by
  rw [memo,vector_get,address_mask]

theorem memo_length (z : Cache T.D.H T.m) (hz : ∀ Y, Compact T.D.B.p (z Y)) :
    (T.memo z).length ≤ 2^T.m + 1 + 2^T.m * T.D.B.N^7 :=
  Codec.vector_length_le _ _ _ (fun _ => T.D.wire_size (hz _))

end Board
end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal
