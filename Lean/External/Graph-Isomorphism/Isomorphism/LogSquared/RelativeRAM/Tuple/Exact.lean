module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.PolarMapped
public import Isomorphism.LogSquared.RelativeRAM.Tuple.Linear

@[expose] public section

/-! # Recovering the exact terminal subgroup and links of a projected search -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual MatchPlay RelativeCosetPlay
variable {n B E r : ℕ} (a : Deck) (τ : RightAction a.G (Fin n)) (i : Fin n)
    (d : Presentation) (b : Alphabet d) (f : d.G →* a.G)

abbrev task (B E : ℕ) := run d b B E n (τ.comap f) i

structure Matches (r : ℕ) (C : Star.Refinement τ i B E) : Prop where
  leaf : C.last.group = (last (τ.comap f) i b.σ (task a τ i d b f B (n^r)).chosen).group.map f
  path : TuplePlay.Path (task a τ i d b f B (n^r)) a f (CosetPlay.links C.chain)

theorem matches_search [Finite b.X] (ho : Function.Surjective f)
    (hw : Nat.card b.X ≤ B) (he : n^r ≤ E)
    (hex : ∃ xs : List b.X, xs.length ≤ b.m ∧ Good (τ.comap f) i b.σ xs B (n^r)) :
    let A : Star.Listing d.G := ⟨d.rows,d.table.all⟩
    let C := Star.Residual.search A (τ.comap f) i b.σ hw b.u hex
    Matches a τ i d b f r (Star.projectRefinement (destination a) A f τ i ho
      (E := E) ⟨C.last,C.chain,C.stops,C.leaves.trans he⟩) := by
  have t := outputs (destination a) ⟨d.rows,d.table.all⟩ f ho (τ.comap f) i b.σ b.u hw hex
  exact ⟨t.1,⟨t.2⟩⟩

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
