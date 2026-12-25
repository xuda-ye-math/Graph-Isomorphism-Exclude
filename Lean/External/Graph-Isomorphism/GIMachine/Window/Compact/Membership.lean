module

public import GIMachine.Window.Compact.Procedure
public import GIMachine.Window.Table
public import GITheory.Group.Sift

@[expose] public section

/-!
# Membership and row retention in the closed procedure

The model of the membership test is connected to subgroup closure on
the original permutation domain. Equality of the Boolean decisions
will later fix the list order as well as the generated group.
-/

namespace GI.RAM.Window.Compact

open GraphIso GraphIso.Cost GraphIso.Sims

variable {n : ℕ}

def rows (ps : List (Table n)) := ps.map PermData.ofPerm

theorem rows_length (ps : List (Table n)) : (rows ps).length = ps.length := List.length_map _

theorem rows_valid (ps : List (Table n)) : GensData.AllValid n (rows ps) := by
  intro g hg
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hg
  exact PermData.valid_ofPerm p

theorem rows_group (ps : List (Table n)) : GensData.denote n (rows ps) = listGroup ps := by
  rw [GensData.denote,listGroup]
  congr 1
  ext p
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
    rw [PermData.denote_ofPerm] at he
    exact he ▸ hq
  · intro hp
    exact ⟨PermData.ofPerm p,List.mem_map_of_mem hp,PermData.denote_ofPerm p⟩

theorem membership (ps : List (Table n)) (p : Table n) :
    memModel n (rows ps) (PermData.ofPerm p) = true ↔ groupMember ps p = true := by
  rw [memModel_iff (rows_valid _) (PermData.valid_ofPerm _),PermData.denote_ofPerm,
    rows_group,groupMember_spec]

def allowance (n m : ℕ) := 200*(n+1)^6*(m+1)

theorem mem_bound (n m : ℕ) : memCost n m ≤ allowance n m := by
  unfold memCost allowance buildCost initCost slotCost insCost itemCost siftCost
  ring_nf
  omega

noncomputable def retain (ps : List (Table n)) (p : Table n) :=
  if groupMember ps p then ps else p :: ps

theorem retain_length (ps : List (Table n)) (p : Table n) :
    (retain ps p).length ≤ ps.length+1 := by
  unfold retain
  split <;> simp

theorem runs_step (ps : List (Table n)) (p : Table n) {m : ℕ} (hm : ps.length ≤ m) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (step n (rows ps) (PermData.ofPerm p))
      (rows (retain ps p)) (allowance n m + 2) := by
  have hb : memCost n (rows ps).length ≤ allowance n m := (mem_bound n (rows ps).length).trans (Nat.mul_le_mul_left (200*(n+1)^6)
    (Nat.add_le_add_right ((rows_length ps).le.trans hm) 1))
  have h := Sims.RunsWithin.memProg (X := Ctx.empty) (body := base.proc Ty.denote)
    (rows_valid ps) (PermData.valid_ofPerm p)
  unfold step retain
  by_cases he : groupMember ps p = true
  · rw [ite_eq_left he]
    exact RunsWithin.bind_le h (Sims.RunsWithin.ite_pos ((membership _ _).mpr he)
      (RunsWithin.ret _)) (by omega)
  rw [ite_eq_right he]
  exact RunsWithin.bind_le h (Sims.RunsWithin.ite_neg
    (Bool.eq_false_iff.mpr (mt (membership _ _).mp he)) (RunsWithin.prim _ _))
    (by simp only [Prim.cost]; omega)

end GI.RAM.Window.Compact
