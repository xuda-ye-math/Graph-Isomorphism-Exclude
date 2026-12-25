module

public import GIReduce.Vector.Affine.Principal.Adjoint

@[expose] public section
set_option backward.proofsInPublic true
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

/-!
# Locating a nonscalar normal layer

Inside a given normal subgroup K the search grows a scalar denominator.
The first nonscalar layer is inspected for a smaller induction problem.
If there is no such restriction, it returns either a projectively abelian
layer or a perfect chief section carrying the lifted simple seed.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

open Search GI.ChiefStep GI.Service

abbrev NormalNode (N : Frame.{0,0} p P d) := Node N.G (Fintype.card P)
abbrev Scalars (N : Frame.{0,0} p P d) : Subgroup N.G := N.adjointFrame.action.left.ker

structure AbelianLayer (N : Frame.{0,0} p P d) (K : N.NormalNode) where
  lower : N.NormalNode
  upper : N.NormalNode
  below : upper.group ≤ K.group
  strict : lower.group < upper.group
  scalar : lower.group ≤ N.Scalars
  active : ¬ upper.group ≤ N.Scalars
  comm : IsMulCommutative (sectionGroup lower.group upper.group)
  center : N.action.layerCenter upper.group = N.action.intertwiners ⊤

structure PerfectLayer (N : Frame.{0,0} p P d) (K : N.NormalNode) where
  w : N.adjointJob.Seed
  below : w.upper.group ≤ K.group
  center : N.action.layerCenter w.upper.group = N.action.intertwiners ⊤

inductive LayerDecision (N : Frame.{0,0} p P d) (K : N.NormalNode) where
  | scalar (he : K.group ≤ N.Scalars)
  | restrict (r : N.StrictRestriction)
  | abelian (u : N.AbelianLayer K)
  | perfect (u : N.PerfectLayer K)

variable [DecidableEq P] (K : N.NormalNode)

def activeLayer (B : N.NormalNode) (hb : B.group ≤ N.Scalars)
    (u : B.Head) (hu : u.upper.group ≤ K.group) (hn : ¬ u.upper.group ≤ N.Scalars)
    (hc : N.action.layerCenter u.upper.group = N.action.intertwiners ⊤) :
    N.LayerDecision K := by
  let W := B.derivedOver N.domain u.upper N.gens N.generated
  letI := u.upper.included N.domain W
  if hp : u.upper.group ≤ W.group then
    have he := (B.section_perfect N.domain u.upper N.gens N.generated).mp hp
    have ht := B.section_nontrivial u.upper u.strict
    have hchief := (u.kind.resolve_left (Group.IsPerfect.not_isMulCommutative _)).2
    let w : N.adjointJob.Seed := {
      lower := B
      upper := u.upper
      silent := ⟨fun g hg => (N.adjointFrame.action.left_eq_one _).mp (hb hg),fun _ _ => rfl⟩
      active := fun h => hn (fun g hg => (N.adjointFrame.action.left_eq_one _).mpr (h g hg))
      chief := hchief
      perfect := he
      seed := u.seed
      inside := (u.witness he).1
      atom := (u.witness he).2 }
    exact .perfect ⟨w,hu,hc⟩
  else
    have he := u.kind.resolve_right (fun h => hp
      ((B.section_perfect N.domain u.upper N.gens N.generated).mpr h.1))
    exact .abelian ⟨B,u.upper,hu,u.strict,hb,hn,he,hc⟩

def inspectActive (B : N.NormalNode) (hb : B.group ≤ N.Scalars)
    (u : B.Head) (hu : u.upper.group ≤ K.group) (ha : ¬ u.upper.group ≤ N.Scalars)
    (hs : N.action.Simple) (hn : 0 < N.dimension) : N.LayerDecision K := by
  have : (listGroup u.upper.gens).Normal := u.upper.generated.symm ▸ u.upper.normal
  match N.inspectLayer u.upper.gens hs hn with
  | .restrict r => exact .restrict r
  | .equal he =>
    rw [u.upper.generated] at he
    exact activeLayer K B hb u hu ha he

structure SearchLedger (N : Frame.{0,0} p P d) (K : N.NormalNode) (budget : ℕ) where
  answer : N.LayerDecision K
  rounds : ℕ
  steps : ℕ
  bound : rounds ≤ budget
  work : steps ≤ rounds * (Fintype.card P ^ 2 + 1)

variable (hs : N.action.Simple) (hn : 0 < N.dimension)

def layerScan (hs : N.action.Simple) (hn : 0 < N.dimension) (hk : ¬ K.group ≤ N.Scalars)
    (k : ℕ) (B : N.NormalNode) (hb : B.group ≤ N.Scalars) (hle : B.group ≤ K.group)
    (hc : Nat.card N.G ≤ 2^k * Nat.card B.group) : N.SearchLedger K k := by
  have hlt := lt_of_le_not_ge hle (fun h => hk (h.trans hb))
  cases k with
  | zero =>
    rw [pow_zero,one_mul] at hc
    have htop := B.group.eq_top_of_card_eq (le_antisymm B.group.card_le_card_group hc)
    exact False.elim (hlt.not_ge (le_top.trans htop.ge))
  | succ k =>
    let r := B.insideStep N.domain K N.gens N.generated hlt
    let U := r.val.upper
    if ht : N.adjointFrame.linearTest U.gens then
      have hU : U.group ≤ N.Scalars := U.generated ▸ (N.scalar_test U.gens).mp ht
      have h : Nat.card N.G ≤ 2^k * Nat.card U.group := by
        rw [pow_succ,mul_assoc] at hc
        exact hc.trans (Nat.mul_le_mul_left _ (subgroup_doubles r.val.strict))
      let z := layerScan hs hn hk k U hU r.property h
      exact ⟨z.answer,z.rounds+1,z.steps+r.val.steps,Nat.succ_le_succ z.bound,
        by rw [Nat.succ_mul]; exact Nat.add_le_add z.work r.val.bound⟩
    else
      have ha : ¬ U.group ≤ N.Scalars := fun h => ht
        ((N.scalar_test U.gens).mpr (U.generated.le.trans h))
      exact ⟨inspectActive K B hb r.val r.property ha hs hn,1,r.val.steps,Nat.succ_pos _,
        by rw [one_mul]; exact r.val.bound⟩

def findLayer (hs : N.action.Simple) (hn : 0 < N.dimension) :
    N.SearchLedger K (Fintype.card P ^ 2) := by
  if ht : N.adjointFrame.linearTest K.gens then
    have hK : K.group ≤ N.Scalars := K.generated ▸ (N.scalar_test K.gens).mp ht
    exact ⟨.scalar hK,0,0,Nat.zero_le _,Nat.zero_le _⟩
  else
    have hk : ¬ K.group ≤ N.Scalars := fun h => ht
      ((N.scalar_test K.gens).mpr (K.generated.le.trans h))
    exact layerScan K hs hn hk _ (Node.bot _ _) bot_le bot_le (by
      have hc := card_le_degree_pow N.π N.faithful
      rw [← pow_two,show Nat.card P = Fintype.card P from Nat.card_eq_fintype_card] at hc
      exact hc.trans (Nat.le_mul_of_pos_right _ Nat.card_pos))

end GI.Vector.Affine.Frame
