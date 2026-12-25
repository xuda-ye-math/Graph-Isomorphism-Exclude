module

public import GITheory.Group.Affine.Summands.Action
public import GITheory.Table.Label.Representation

@[expose] public section

/-!
# A numbered auxiliary permutation representation of the affine group
-/

namespace GI.Affine.Chart

open GI.Linear GI.Tables

variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    [Group G] {H : Subgroup (V ≃ₗ[K] V)} {t : ℕ}
    (A : Chart G H) {B : Blocks H t} (E : B.Explicit)

def roster : Roster (A.action E) where
  points := E.points.dedup
  distinct := List.nodup_dedup _
  closed := fun _ _ _ => List.mem_dedup.mpr (E.covers _)

theorem surjective : Function.Surjective (A.roster E).atRow := fun x =>
  List.get_of_mem (List.mem_dedup.mpr (E.covers x))

def layer : Layer (A.roster E).action (A.outer B) where
  parent i := ((A.roster E).atRow i).fst
  covers := by
    intro j
    obtain ⟨i,hi⟩ := A.surjective E ⟨j,0⟩
    exact ⟨i,congrArg Sigma.fst hi⟩
  respects := by
    intro i g
    rw [Roster.equivariant,A.action_first]

theorem roster_faithful : Function.Injective (A.roster E).action.toPerm := by
  rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
  intro g hg
  apply A.kernel E
  intro x
  obtain ⟨i,rfl⟩ := A.surjective E x
  have he : (A.roster E).action.act i g⁻¹ = i := DFunLike.congr_fun
    (MonoidHom.mem_ker.mp hg) i
  have hh := (A.roster E).equivariant i g⁻¹
  rw [he] at hh
  change _ = A.move E g⁻¹⁻¹ _ at hh
  rw [inv_inv] at hh
  exact hh.symm

def representation (ht : 1 ≤ t) : Label.Representation G where
  n := (A.roster E).points.length
  m := t
  positive := ht.trans (A.layer E).parent_count
  action := (A.roster E).action
  faithful := A.roster_faithful E
  outer := A.outer B
  layer := A.layer E

theorem degree [Finite V] (ht : 1 ≤ t) : (A.representation E ht).n ≤ Nat.card V := by
  let e := Equiv.ofBijective _ ⟨(A.roster E).injective,A.surjective E⟩
  have h := (Nat.card_congr e).le.trans B.degree
  rw [Roster.Index,Nat.card_fin] at h
  exact h

end GI.Affine.Chart
