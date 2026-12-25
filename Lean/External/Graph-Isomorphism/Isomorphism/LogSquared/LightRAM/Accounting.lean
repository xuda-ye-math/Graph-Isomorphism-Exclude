module

public import Isomorphism.LogSquared.LightRAM.Grid

@[expose] public section

/-!
# Charging the executed dialogue

Every occurrence of a child is a separate computed-basis question.
All filtering happens after those occurrences have been charged.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.RAM.ShortRead
open GI.Position.Batches.Mixed

private theorem tree_calls {G P ι F : Type} [Field F] [Finite F] [DecidableEq F] {t : ℕ} [Group G] [DecidableEq ι]
    [Fintype P] [DecidableEq P] [DecidableEq G] [Finite G]
    {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {W : Vector.Plan ι t}
    (e : Module.Basis (Fin k) (ZMod p) F)
    (aux : GI.Auxiliary.Solver.{0,0} F) (ops : Operations.{0} P F) :
    (Vector.State.executedTree (W := W) (G := G) e aux ops).next =
      fun x => x.calls e aux ops := by
  simp only [Vector.State.executedTree_eq,Vector.State.tree,Vector.State.calls_eq]

namespace Job

variable (a : Job)

private theorem pays_tree {X : Type*} (T : GI.Selection.Tree X) (c : X → ℕ)
    (x : X) (m : X → Job) (f : X → List X) (hf : T.next = f)
    (ht : (f x).length ≤ c x) (he : ∀ y, (m y).work = T.total c y) :
    ((f x).map m).length + (((f x).map m).map work).sum ≤ T.total c x := by
  rw [GI.Selection.Tree.unfold_total,hf,List.length_map,List.map_map]
  exact Nat.add_le_add ht (le_of_eq (congrArg (fun g => ((f x).map g).sum)
    (funext he)))

theorem pays : a.children.length + (a.children.map work).sum ≤ a.work := by
  suffices h : (a.children.map erase).length +
      ((a.children.map erase).map work).sum ≤ a.work by
    rw [List.length_map,List.map_map] at h
    exact h
  rw [a.children_eq]
  unfold service
  rw [← a.z.calls_eq a.B.e a.aux a.ops]
  refine pays_tree _ (fun y => y.expense a.B.e a.aux a.ops) a.z
    a.plain (fun y => y.calls a.B.e a.aux a.ops)
    (tree_calls a.B.e a.aux a.ops) ?_ (fun _ => rfl)
  rw [Vector.State.calls]
  exact (List.length_filterMap_le _ _).trans (Nat.le_add_right _ _)

theorem descend (h : a.tracked) {b : Job} (hb : b ∈ a.children) :
    b.tracked ∧ b.B = a.B ∧ b.N.degree < a.N.degree ∧ b.N.n ≤ a.N.n ∧
      b.N.m ≤ b.N.n * b.N.n := by
  have hx := List.mem_map_of_mem (f := erase) hb
  rw [a.children_eq] at hx
  suffices b.erase.tracked ∧ b.erase.B = a.B ∧ b.erase.N.degree < a.N.degree ∧
      b.erase.N.n ≤ a.N.n ∧ b.erase.N.m ≤ b.erase.N.n * b.erase.N.n from this
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hx
  rw [← he]
  have hd := a.z.child_degree a.B.e a.service w hw
  obtain ⟨i,q,hq,rfl⟩ := a.z.child_mem a.B.e a.service w hw
  exact ⟨a.A.child_matches a.z h _ i q hq _,rfl,hd,a.N.child_size _ i q hq _⟩

end Job

def machine (mail : Job → Bits) : Replay.Machine Job where
  children := Job.children
  input := mail
  answer := Job.answer
  fee := Job.work
  pays := Job.pays

theorem inherited {mail : Job → Bits} {r a : Job} (hr : r.tracked)
    (h : (machine mail).Visit r a) :
    a.tracked ∧ a.B = r.B ∧ a.N.degree ≤ r.N.degree ∧ a.N.n ≤ r.N.n ∧
      a.N.m ≤ r.N.m + r.N.n * r.N.n := by
  induction h with
  | root => exact ⟨hr,rfl,le_rfl,le_rfl,Nat.le_add_right _ _⟩
  | @child x y _ hy ih =>
    simp only [machine] at hy
    obtain ⟨hg,hs,hd,hn,hm⟩ := @Job.descend x ih.1 y hy
    have dn := hn.trans ih.2.2.2.1
    exact ⟨hg,hs.trans ih.2.1,hd.le.trans ih.2.2.1,dn,
      hm.trans ((Nat.mul_le_mul dn dn).trans (Nat.le_add_left _ _))⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
