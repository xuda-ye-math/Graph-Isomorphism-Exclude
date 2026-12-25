module

public import GIReduce.Position.Batches.Candidates
public import GIReduce.Query.Visit

@[expose] public section

/-!
# Visiting the eligible batch elements

For each element, finish its intersections and immediately place the
result in the ambient group. Flattening the resulting lists skips
empty answers and gives the independent candidates in order.
-/

namespace GI.Position.Batches.Coupling

open GI.FiniteAlgebra.Transport

variable {S T H : Type*} [Group S] [Group T] [Group H]
  (φ : S →* H) (ψ : T →* H) (z : H) (gs : List S)
  (solve : S → Query (Pair.Reply (H := T)) (Option (GeneratorCoset T)))
  (f : ∀ p : Pair T, p.Reply)

def placeOne (g : S) : Query (Pair.Reply (H := T)) (List (GeneratorCoset H)) :=
  (solve g).bind fun c => .done (placed ψ (φ g * z) c)

def placeAll : Query (Pair.Reply (H := T)) (List (GeneratorCoset H)) :=
  (Query.visit (placeOne φ ψ z solve) gs).bind fun ls => .done ls.flatten

theorem placeAll_run : (placeAll φ ψ z gs solve).run f =
    byElements φ ψ z gs (fun g => (solve g).run f) := by
  simp only [placeAll,Query.run_bind,Query.visit_run,placeOne,Query.run,byElements,
    List.flatMap_def]

theorem placeAll_count (k : ℕ) (h : ∀ g ∈ gs, ((solve g).requests f).length ≤ k) :
    ((placeAll φ ψ z gs solve).requests f).length ≤ gs.length*k := by
  rw [placeAll,Query.requests_bind,Query.requests,List.append_nil]
  apply Query.visit_count
  intro g hg
  rw [placeOne,Query.requests_bind,Query.requests,List.append_nil]
  exact h g hg

end GI.Position.Batches.Coupling
