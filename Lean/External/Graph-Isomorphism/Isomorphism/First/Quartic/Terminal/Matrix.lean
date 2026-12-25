module

public import Isomorphism.First.Quartic.Terminal.Build

@[expose] public section

/-!
# Two nested scans for a square matrix

Both scans delimit their outputs by an explicit vector length. The
query log is the row-major product traversal used by the fixed solver.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables

universe u

variable {ι : Type u} (D : ι → Domain) (m : ι → ℕ)
    (call : ∀ i, Fin (m i) → Fin (m i) → (D i).B.Cmd (Answer (D i).H)) (src : ι → Bits)

abbrev RowIndex := Σ i, Fin (m i)

abbrev GridIndex := Σ a : RowIndex m, Fin (m a.1)

theorem matrix (hm : Transform src (fun i => Codec.nat.put (m i)))
    (each : Run (fun a : GridIndex m => (D a.1.1).B)
      (fun a => Codec.nat.put a.2.val ++ (Codec.nat.put a.1.2.val ++ src a.1.1))
      (fun a => (D a.1.1).wire ((call a.1.1 a.1.2 a.2).run (D a.1.1).B.f))
      (fun a => (call a.1.1 a.1.2 a.2).requests (D a.1.1).B.f)) :
    Run (fun i => (D i).B) src
      (fun i => grid (D i) ((Fixed.matrix (call i)).run (D i).B.f))
      (fun i => (Fixed.matrix (call i)).requests (D i).B.f) := by
  let length := fun a : RowIndex m => m a.1
  let data := fun a : RowIndex m => Codec.nat.put a.2.val ++ src a.1
  have hlen : Transform data (fun a => Codec.nat.put (length a)) :=
    fun e hw => hm (fun i => (e i).1) (readNat hw).2
  let out := fun i a b => (D i).wire ((call i a b).run (D i).B.f)
  let log := fun i a b => (call i a b).requests (D i).B.f
  have row := Run.array (B := fun a : RowIndex m => (D a.1).B) length data
    (fun a => out a.1 a.2) (fun a => log a.1 a.2) hlen each
  have all := Run.array (B := fun i => (D i).B) m src
    (fun i a => Codec.nat.put (m i) ++ (List.finRange (m i)).flatMap (out i a))
    (fun i a => (List.finRange (m i)).flatMap (log i a)) hm row
  refine all.congr (fun _ => rfl) ?_ ?_
  · intro i
    simp only [grid_eq,vector_eq,Fixed.matrix_apply,out]
  · intro i
    rw [Fixed.matrix,Query.requests_bind,Query.requests,List.append_nil,
      Collect.requests,Layer.pairs,List.product,List.flatMap_assoc]
    simp only [List.flatMap_map,log]

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal
