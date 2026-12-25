module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Task

@[expose] public section

/-!
# Matching frame visits to the exact annotated accounting
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches.Mixed GI.Primitive Module

namespace Task

variable (a : Task)

abbrev C := a.S.rule a.N

abbrev Event := a.N.Detailed a.C

def scan : List a.Event := a.S.rule.scanned a.S.ops a.S.e a.S.ht a.z

def target (q : a.Event) : Option Task :=
  (a.S.rule.child a.z q).map (Task.mk a.S)

theorem order : a.children = a.scan.filterMap a.target := by
  rw [children,CoverRule.children,List.map_filterMap]
  rfl

theorem scan_le : a.scan.length ≤ a.work := Nat.le_add_right _ _

theorem pays : a.children.length + (a.children.map fee).sum ≤ a.fee := by
  have h : a.children.length ≤ a.work := by
    rw [a.order]
    exact (List.length_filterMap_le _ _).trans a.scan_le
  refine (Nat.add_le_add_right h _).trans ?_
  rw [children,List.map_map]
  exact (CoverRule.accounting a.S.rule a.S.ops a.S.e a.S.ht a.z).symm.le

theorem descend (h : a.Good) {b : Task} (hb : b ∈ a.children) :
    b.Good ∧ b.S = a.S ∧ b.N.degree < a.N.degree ∧ b.N.n ≤ a.N.n ∧
      b.N.m ≤ b.N.n * b.N.n := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
  rw [CoverRule.children_eq] at hw
  have hd := a.S.rule.recipe.smaller_degree a.S.ops a.S.e a.S.ht a.z w hw
  have hm := a.S.rule.recipe.smaller_space a.S.ops a.S.e a.S.ht a.z w hw
  refine ⟨⟨hd.le.trans h.1,?_⟩,rfl,hd,hm⟩
  obtain ⟨i,q,hq,he⟩ := a.S.rule.recipe.child_mem a.S.ops a.S.e a.S.ht a.z w hw
  change Policy.Valid a.S.policy w.val
  rw [he]
  exact Policy.child _ _ h.2 a.C i q hq _

end Task

def machine (mail : Task → Bits) : Replay.Machine Task where
  children := Task.children
  input := mail
  answer := Task.reply
  fee := Task.fee
  pays := Task.pays

theorem inherited {mail : Task → Bits} {r a : Task} (hr : r.Good)
    (h : (machine mail).Visit r a) :
    a.Good ∧ a.S = r.S ∧ a.N.degree ≤ r.N.degree ∧ a.N.n ≤ r.N.n ∧
      a.N.m ≤ r.N.m + r.N.n * r.N.n := by
  induction h with
  | root => exact ⟨hr,rfl,le_rfl,le_rfl,Nat.le_add_right _ _⟩
  | @child x y _ hy ih =>
    simp only [machine] at hy
    obtain ⟨hg,hs,hd,hn,hm⟩ := @Task.descend x ih.1 y hy
    have dn := hn.trans ih.2.2.2.1
    exact ⟨hg,hs.trans ih.2.1,hd.le.trans ih.2.2.1,dn,
      hm.trans ((Nat.mul_le_mul dn dn).trans (Nat.le_add_left _ _))⟩
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

