module

public import GIReduce.Bound.LogSquared.Equations.Vectors

@[expose] public section

/-!
# Computing and charging every displacement comparison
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
variable {p l s M : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N}
    {seed : x.Seed} (D : Affine.Rows seed l) (T : Numbered d s N.G)

variable (B : Linear N R c w u work calls) (f : Inputs R c w u)

def pairs (l : ℕ) := List.finRange l ×ˢ List.finRange l

def test (z : Fin l × Fin l) := B.compare (D.source z.1) (D.target z.2)

def batch := Collect.fill N.reject (test D B) (pairs l)

def grid (Y : Fin l × Fin l → N.Clipped) (i j : Fin l) := (Y (i,j)).data

theorem accurate (h : Checks f (batch D B)) : Accurate D (grid ((batch D B).run f)) := by
  intro i j
  have hp : (i,j) ∈ pairs l := List.mem_product.mpr ⟨List.mem_finRange i,List.mem_finRange j⟩
  rw [entries,grid,batch,Collect.at_index _ _ _ _ hp]
  apply B.exact
  intro z hz
  apply h
  rw [batch,Collect.requests]
  exact List.mem_flatMap.mpr ⟨(i,j),hp,hz⟩

theorem batch_price :
    (batch D B).localCost f ≤ l^2*work ∧ ((batch D B).requests f).length ≤ l^2*calls := by
  have h : (pairs l).length = l^2 := by rw [pairs,List.length_product,List.length_finRange,sq]
  rw [batch,Collect.localCost,Collect.requests,← h]
  exact ⟨Query.map_sum_le _ _ _ (fun z _ => (B.priced (D.source z.1) (D.target z.2) f).1),
    Query.flatMap_length_le _ _ _ (fun z _ => (B.priced (D.source z.1) (D.target z.2) f).2)⟩


end GI.LogSquared.Wide.Equations
end
