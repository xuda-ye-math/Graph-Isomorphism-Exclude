module

public import GITheory.Group.Services.Search.Smaller
public import GITheory.Group.Blocks.Kernel

@[expose] public section

/-!
# Explicit invariant partitions

The relation test is stored with the partition so recursive actions
can use the computed relation without repeating the search for blocks.
-/

namespace GI.Service

variable {G X : Type*} [Group G]

structure Partition (D : Domain G X) where
  r : Setoid X
  dec : DecidableRel r.r
  invariant : D.ρ.Invariant r

attribute [instance] Partition.dec

namespace Partition

variable {D : Domain G X} (P : Partition D)

def action := D.ρ.onBlocks _ P.invariant

def points := (D.points.map (Quotient.mk P.r)).dedup

theorem covers (x : Quotient P.r) : x ∈ P.points := by
  induction x using Quotient.inductionOn with
  | _ x => exact List.mem_dedup.mpr (List.mem_map_of_mem (D.covers x))

def domain (h : Function.Injective P.action.toPerm) : Domain G (Quotient P.r) :=
  ⟨P.action,h,P.points,P.covers,List.nodup_dedup _⟩

theorem stable (x : X) : (D.restrict P.action.toPerm.ker).Stable (P.r x) := by
  intro y hy g
  exact P.r.trans hy (P.r.symm ((RightAction.block_kernel P.invariant _).mp g.property y))

theorem exists_other (h : P.r ≠ ⊤) (x : X) : ∃ y, ¬ P.r x y := by
  by_contra! he
  exact h (Setoid.eq_top_iff.mpr (fun a b => P.r.trans (P.r.symm (he a)) (he b)))

variable [Fintype X] [DecidableEq X] [DecidableEq G] (s : List G)

def kernel := D.reduce (D.ρ.kernelList P.action D.points P.points s)

theorem kernel_eq (hs : listGroup s = ⊤) : listGroup (P.kernel s) = P.action.toPerm.ker := by
  rw [kernel,D.reduce_eq,RightAction.kernelList_correct _ _ _ _ _ P.covers
    (D.ρ.sum_base_of_faithful _ _ _ D.covers D.faithful _),hs,top_inf_eq]

theorem kernel_length : (P.kernel s).length ≤ (Fintype.card X)^2 := D.reduce_bound _

end Partition

namespace Domain

variable [Fintype X] [DecidableEq X] [Nontrivial X] (D : Domain G X) (s : List G)
    (hs : listGroup s = ⊤)

def blocks : Partition D :=
  let R := Blocks.search D.ρ D.points s
  ⟨Blocks.partition D.ρ D.points s D.covers,fun x y =>
    (inferInstance : Decidable ((x,y) ∈ R)),(Blocks.search_maximal _ _ _ D.covers hs).invariant⟩

theorem maximal : D.ρ.MaximalPartition (D.blocks s hs).r :=
  Blocks.search_maximal _ _ _ D.covers hs

theorem primitive_of_bot [Nontrivial G] (h : (D.blocks s hs).r = ⊥) : D.ρ.Primitive := by
  have hk : D.ρ.toPerm.ker ≤ (MonoidHom.id G).ker :=
    (D.ρ.toPerm.ker_eq_bot D.faithful).le.trans bot_le
  rcases RightAction.primitive_or_partition _ Function.surjective_id hk with hp | ⟨r,hr,hb,ht⟩
  · exact hp
  have he := D.maximal s hs
  rw [h] at he
  exact False.elim (hb (bot_unique (he.maximal r hr ht bot_le)))

end Domain
end GI.Service
