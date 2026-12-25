module

public import GIReduce.Bound.LogSquared.Equations.Batch

@[expose] public section

/-!
# Recovering the affine answer from a batch and one table
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
variable {p l s M v t : ℕ} [Fact p.Prime]
    {N : GI.Vector.Affine.Frame.{0,0} p (Fin s) d} {x : GI.Vector.Affine.Job N}
    {seed : x.Seed} (D : Affine.Rows seed l) (T : Numbered d s N.G)
    (B : Linear N R c w u work calls) (f : Inputs R c w u)
    (A : Service T R c w u M v t) (fee : ℕ)

variable (h : Room s l M T.gens.length)

def perfect : Dialogue R c w u N.Raw :=
  (batch D B).bind fun Y => solveRows D T (grid Y) h A fee

theorem perfect_good (hs : N.action.Simple) (hf : Checks f (perfect D T B A fee h)) :
    x.Good ((perfect D T B A fee h).run f) := by
  unfold Checks at hf
  rw [perfect,Query.requests_bind] at hf
  have hl := accurate D B f (fun z hz => hf z (List.mem_append_left _ hz))
  have hx := solveRows_exact D T _ h A fee f hs hl
    (fun z hz => hf z (List.mem_append_right _ hz))
  rw [perfect,Query.run_bind]
  refine ⟨hx.1,?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_fin,← sq]
  exact hx.2

theorem perfect_price :
    let Q := perfect D T B A fee h
    Q.localCost f ≤ l^2*work + (fee + v) ∧ (Q.requests f).length ≤ l^2*calls + t := by
  dsimp only [perfect]
  rw [Query.localCost_bind,Query.requests_bind,List.length_append]
  have hl := batch_price D B f
  have hx := solveRows_price D T (grid ((batch D B).run f)) h A fee f
  exact ⟨Nat.add_le_add hl.1 hx.1,Nat.add_le_add hl.2 hx.2⟩


end GI.LogSquared.Wide.Equations
end
