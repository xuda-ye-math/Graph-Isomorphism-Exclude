module

public import GIReduce.Bound.Ordinary.Elementary.Plan

@[expose] public section

/-!
# Terminal responses of the cut tree

A small module goes directly to the existing affine solver. A large
simple module issues one request, followed immediately by truncation.
Neither step enlarges the permutation domain.
-/

noncomputable section

namespace GI.Vector.Affine.Large.Plan

open GI.Faithful GI.Faithful.Inflated

variable {p d k s b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M N : Frame.{0,0} p P d} (x : Job N) (h : N.Bounds s)

def small [DecidableEq P] (M : Frame.{0,0} p P d) (A : AffineSolver d k) (ha : A.Priced b)
    (hs : N.bits ≤ (d+2+Nat.clog 2 s)^k) : Plan M k s b x where
  tree :=
    let z := A.run (s^2) x (h.fits hs)
    .charge (1+z.2) (.done (x.fromReply z.1))
  correct _ _ := x.fromReply_exact _
  mass _ := Nat.zero_le _
  work _ := by
    have hc := ha (s^2) x (h.fits hs)
    have hz : 1 ≤ (projectedCap d s)^40 + (s^12+3) := by omega
    simp only [Query.localCost,Nat.add_zero]
    exact (Nat.add_le_add_right (Nat.add_le_add hz hc) _).trans (two_le _)

def submit (b : ℕ) (u : M.Source N) (hn : 0 < N.dimension) (hi : N.action.Simple)
    (hw : (d+2+Nat.clog 2 s)^k < N.bits) : Plan M k s b x where
  tree := .charge (node N s) <|
    .ask ⟨N,u,x,h,hn,hi,hw⟩ fun r => .done (N.clip r)
  correct f hf := x.clip_good _ (hf _ (List.mem_cons_self ..))
  mass _ := by
    simp only [Query.requests,spent,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Leaf.mass,le_refl]
  work _ := by
    simp only [Query.localCost,Nat.add_zero]
    exact (Nat.add_le_add_right (node_le h) _).trans (two_le _)

theorem positive (hw : (d+2+Nat.clog 2 s)^k < N.bits) : 0 < N.dimension := by
  by_contra! hz
  rw [Frame.bits,Nat.eq_zero_of_le_zero hz,pow_zero,Nat.clog_one_right] at hw
  omega

end GI.Vector.Affine.Large.Plan
