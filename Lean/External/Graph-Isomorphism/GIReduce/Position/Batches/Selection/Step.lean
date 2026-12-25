module

public import GIReduce.Position.Batches.Selection.Correct

@[expose] public section

/-!
# One proper subgroup, uniformly for every quotient

Adjoin the common point stabilizer in J to the corrected generators.
The resulting subgroup is proper, projects onto H/J, and contains the
joint simple kernel. The output is compressed on the original domain.
-/

namespace GI.Position.Batches.Selection

universe u v
variable {H : Type u} [Group H] {P : Type v} {J : Subgroup H} [J.Normal]

structure Step (H : Type u) [Group H] (n : ℕ) where
  gens : List H
  length : gens.length ≤ n
  proper : listGroup gens ≠ ⊤
  preserves : ∀ {G : Type u} [Group G] [Finite G] (q : H →* G),
    abelianOrder q.range ≤ abelianOrder ((listGroup gens).map q)

namespace Flag

variable [Fintype P] [DecidableEq P] (D : Flag J)
  [Fintype (Orbit D.V)] [DecidableEq (Orbit D.V)]
  (ρ : RightAction H P) (ps : List P) (js : List H)
  (hρ : Function.Injective ρ.toPerm) (hp : ∀ p, p ∈ ps) (hj : listGroup js = J)
  (as : List H) (r : D.Roster as) (s : List H) (hs : listGroup s = ⊤)

def update : List H :=
  D.fixer ρ ps js as ++ s.map fun g => D.adjust ρ ps js as g as

theorem update_length (hf : Function.Injective ρ.toPerm) (hh : ∀ p, p ∈ ps) :
    (D.update ρ ps js as s).length ≤ js.length +
      (as.length + ps.length) * (Fintype.card P + Fintype.card (Orbit D.V)) + s.length := by
  rw [update,List.length_append,List.length_map]
  exact Nat.add_le_add_right (D.fixer_length ρ ps js hf hh as) _

include hρ hp hj

theorem joint_le : D.joint as ≤ (listGroup (D.update ρ ps js as s)).subgroupOf J := by
  intro j hj'
  rw [Subgroup.mem_subgroupOf,update,listGroup_append]
  exact (show listGroup (D.fixer ρ ps js as) ≤ _ from le_sup_left) ((D.fixer_spec ρ ps js hρ hp hj as _).mpr
    ⟨j.property,D.joint_fixes as j hj'⟩)

include r

theorem update_proper : listGroup (D.update ρ ps js as s) ≠ ⊤ := by
  have : Finite H := Finite.of_injective _ hρ
  have hle : listGroup (D.update ρ ps js as s) ≤ D.preserve r := by
    rw [update,listGroup_append]
    refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
    · intro g hg a ha
      exact ⟨a,ha,((D.fixer_spec ρ ps js hρ hp hj as _).mp hg).2 a ha⟩
    · rintro _ hg
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
      exact (D.adjust_spec ρ ps js hρ hp hj as r g as r.unique).2
  exact fun he => D.preserve_proper r (top_unique (he.ge.trans hle))

include hs

theorem update_covers : listGroup (D.update ρ ps js as s) ⊔ J = ⊤ := by
  rw [sup_comm]
  apply top_unique
  refine hs.ge.trans ((Subgroup.closure_le _).mpr ?_)
  intro g hg
  let u := D.adjust ρ ps js as g as
  have he : u*g⁻¹ ∈ J := (D.adjust_spec ρ ps js hρ hp hj as r g as r.unique).1
  have hu : u ∈ listGroup (D.update ρ ps js as s) :=
    Subgroup.subset_closure (List.mem_append_right _ (List.mem_map_of_mem hg))
  exact Subgroup.mem_sup_of_normal_left.mpr
    ⟨_,J.inv_mem he,u,hu,by rw [mul_inv_rev,inv_inv,inv_mul_cancel_right]⟩

variable [DecidableEq H]

def step : Step H (Nat.card P * Nat.card P) :=
  let us := D.update ρ ps js as s
  let cs := compressWith (Sift.fastMember ρ ps) us
  let hc := Sift.fastCompress_correct ρ hρ ps hp us
  ⟨cs,hc.2,by rw [show listGroup cs = _ from hc.1]; exact D.update_proper ρ ps js hρ hp hj as r s,
    by
      intro G _ _ q
      let : Finite H := Finite.of_injective _ hρ
      rw [show listGroup cs = _ from hc.1]
      exact invariant q J _ (D.update_covers ρ ps js hρ hp hj as r s hs) (D.joint as)
        (D.abelian_joint as).le (D.joint_le ρ ps js hρ hp hj as s)⟩

end Flag
end GI.Position.Batches.Selection
