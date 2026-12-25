module

public import Isomorphism.First.Caller.Layer.Size
public import GIMachine.First.Stage.Price
public import GIMachine.First.Matrix.Vector

@[expose] public section

/-!
# Matching the hierarchy packet and the ordered request sequence

The primitive layer uses the Cartesian product of two increasing finite
ranges. Its matrix encoding contains the outer dimension and a dimension
for each row. These are exactly the loops and fields of the builder.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Traversal

open GI.RAM GI.RAM.First.Stage GI.Tables

theorem vector_eq {β : Type} {m : ℕ} (c : Codec β) (v : Fin m → β) :
    (c.vector m).put v = Codec.nat.put m ++ (List.finRange m).flatMap (fun i => c.put (v i)) := by
  rw [First.Matrix.vector_bits, List.ofFn_eq_map, List.flatMap_def]

theorem packet_eq {G : Type} [Group G] {d s m : ℕ} (R : Faithful.Numbered d s G)
    (σ : RightAction G (Fin m)) (c : Cells G m) :
    (header R σ ++ Codec.nat.put m) ++ gridBits (fun i j =>
      (Faithful.Payload.cosetCodec s).option.put ((c i j).map (GeneratorCoset.project R.action))) =
      (packet R σ c).encode := by
  let a := (Faithful.Payload.cosetCodec s).option
  let f := fun i j => (c i j).map (GeneratorCoset.project R.action)
  have e : (packet R σ c).encode = header R σ ++ ((a.vector m).vector m).put f := by
    simp only [packet, Packet.encode, header, First.Request.header, List.append_assoc]
    change _ = Codec.nat.put s ++ (Codec.nat.put m ++
      (Codec.nat.put (columns R σ).length ++ (First.Request.pairs (columns R σ) ++ _)))
    rw [← List.append_assoc (Codec.nat.put (columns R σ).length)]
    rfl
  rw [e, vector_eq, List.append_assoc]
  simp only [vector_eq, gridBits, a, f]
  rfl

theorem log_eq {Q : Type} {m : ℕ} (g : Fin m × Fin m → List Q) :
    gridLog (fun i j => g (i,j)) = (Layer.pairs m).flatMap g := by
  rw [Layer.pairs, List.product, List.flatMap_assoc]
  simp only [List.flatMap_map, gridLog]
  rfl

theorem subcharge {Q I : Type} (g : I → List Q) (f : Q → ℕ) (l : List I)
    {i : I} (hi : i ∈ l) : ((g i).map f).sum ≤ ((l.flatMap g).map f).sum := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append]
    rcases List.mem_cons.mp hi with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

variable {d a n m : ℕ} {r : Rates} {M : Orbits.Services r a}
    (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) {ρ : RightAction w.baseGroup (Fin n)}
    {σ : RightAction w.baseGroup (Fin m)} (p : Layer ρ σ) (c : Cells w.baseGroup n)
    (hn : n ≤ (w.firstTable h hf).rows) (hp : ∀ i, (p.children i).action.Primitive)

def visit (M : Orbits.Services r a) :=
  p.visit (w.firstBase h hf) c (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd)
    hn hp (M d hd)

def allPairs (M : Orbits.Services r a) :=
  p.advance (w.firstBase h hf) c (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd)
    hn hp (M d hd)

theorem requests (M : Orbits.Services r a) :
    gridLog (fun i j => (visit hd w h hf p c hn hp M (i,j)).requests f) =
      (allPairs hd w h hf p c hn hp M).requests f := by
  rw [log_eq (fun ij => (visit hd w h hf p c hn hp M ij).requests f), allPairs,
    Layer.advance, Query.requests_bind, Query.requests, List.append_nil, Collect.requests]
  rfl

theorem cost_le (M : Orbits.Services r a) (i j : Fin m) :
    Orbits.cost w h hf f (visit hd w h hf p c hn hp M (i,j)) ≤
      cost w h hf f (allPairs hd w h hf p c hn hp M) := by
  rw [cost, Orbits.cost, allPairs, Layer.advance, Query.requests_bind, Query.requests,
    List.append_nil, Collect.requests, Query.localCost_bind, Query.localCost, Nat.add_zero,
    Collect.localCost]
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    exact List.le_sum_of_mem (List.mem_map_of_mem (Layer.pairs_mem i j))
  · exact subcharge (fun ij => (visit hd w h hf p c hn hp M ij).requests f)
      (Resolve.volume w h hf) _ (Layer.pairs_mem i j)

end GI.Graph.FirstPlans.Frame.Layers.Traversal
