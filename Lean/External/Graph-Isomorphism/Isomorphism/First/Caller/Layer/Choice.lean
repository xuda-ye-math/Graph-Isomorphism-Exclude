module

public import Isomorphism.First.Caller.Layer.Interface

@[expose] public section

/-!
# Bit interface of the deterministic parent-map primitive

Only the row action and its ordered generator list enter the computation.
The result records the exact class numbering used by the hierarchy.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables

def rowInput {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n)) (gs : List G) :=
  Codec.nat.put n ++ (Codec.permutation n).list.put (gs.map ρ.toPerm)

structure Choice where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n)) (gs : List G)
      (hg : listGroup gs = ⊤) (hn : 2 ≤ n) (u : State),
    First.low u → First.high k u →
    RunsTo (program k) (u.set 0 (rowInput ρ gs))
      (u.set 0 (legend (Least.layer ρ gs hg hn))) (A k * (16+n+gs.length)^b)

end GI.Graph.FirstPlans.Frame.Layers
