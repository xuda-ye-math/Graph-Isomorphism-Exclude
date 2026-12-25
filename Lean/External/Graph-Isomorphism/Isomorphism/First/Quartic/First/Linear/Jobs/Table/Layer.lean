module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Reduction

@[expose] public section

/-!
# One step in the deterministic hierarchy

Above a nonsingleton state the next action is the least nontrivial
block quotient. Its grid is exactly the output of `Layer.advance`. No
strong generators or choices of a quotient action enter the input.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Session.Board

open GI.Tables GI.RAM GI.RAM.Formula GI.Faithful
open GI.Graph.FirstPlans.Frame.Layers (packet columns)

variable {x : Session} {k : ℕ} (b : x.Board)

theorem length : b.word.length ≤ (x.t.measure x.R)^14 := by
  have h := x.t.min_measure x.R
  have dim := x.t.header x.R
  have bound := b.bounded
  refine (Nat.le_add_left _ 16).trans ?_
  apply Size.packet b.table h
  · change x.s + 1 ≤ _
    omega
  · change b.n + 1 ≤ _
    omega
  · change (x.R.gens.map (x.R.action.prod b.action.toPerm)).length ≤ _
    rw [List.length_map]
    exact x.t.gens_le x.R
  intro i j c hc
  change (b.cell i j).map (GeneratorCoset.project x.R.action) = some c at hc
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hc
  change (a.generators.map x.R.action).length ≤ _
  rw [List.length_map]
  exact Size.up (by omega) ((b.small i j a ha).trans
    (Nat.pow_le_pow_left (show x.s ≤ x.t.measure x.R by omega) 2)) (by decide)

variable (hd : 5 ≤ x.d) (M : PrimitiveService x.r x.d k) (h : 2 ≤ b.n)

abbrev parent := Least.layer b.action x.R.gens x.R.generated h
abbrev upper := Least.action b.action x.R.gens x.R.generated h
abbrev arity := BlockIndex.count (Least.relation b.action x.R.gens h)
abbrev top := Least.positive b.action x.R.gens h
abbrev orbit := Least.transitive b.action x.R.gens x.R.generated h b.transitive
abbrev primitive := Least.primitive b.action x.R.gens x.R.generated h b.transitive

abbrev stage := (b.parent h).advance x.R b.cell x.t ((by decide : 1 ≤ 5).trans hd)
  b.bounded (b.primitive h) M

abbrev above :=
  (Hierarchy.build x.R.gens x.R.generated (b.upper h) (b.top h) (b.orbit h)).run x.R x.t
    ((by decide : 1 ≤ 5).trans hd) M ((b.parent h).parent_count.trans b.bounded)

theorem step : b.solve hd M = (b.stage hd M h).bind (b.above hd M h) := by
  rcases b with ⟨n,ρ,c,hn,bound,ht,hc,hs⟩
  change 2 ≤ n at h
  match n with
  | 0 => omega
  | 1 => omega
  | n+2 =>
    unfold solve
    rw [Hierarchy.build,Hierarchy.run]

theorem last (h : ¬ 2 ≤ b.n) :
    b.solve hd M = .charge (x.t.measure x.R ^ x.r.operation)
      (.done (b.cell ⟨0,b.positive⟩ ⟨0,b.positive⟩)) := by
  rcases b with ⟨n,ρ,c,hn,bound,ht,hc,hs⟩
  change ¬ 2 ≤ n at h
  obtain rfl : n = 1 := by omega
  unfold solve
  rw [Hierarchy.build,Hierarchy.run]
  rfl

end GI.Quartic.TableRAM.Session.Board

