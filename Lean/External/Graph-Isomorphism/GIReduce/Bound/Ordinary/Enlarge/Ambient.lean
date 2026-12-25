module

public import GIReduce.Bound.Ordinary.Enlarge.Goal

@[expose] public section

/-!
# Faithful product actions for lifting the common image

The original cover need not satisfy the class bound at d. The
larger parameter m + m is used solely for generator compression.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side)

section

variable {X Y : Type} [Group X] [Group Y] {i j : ℕ}
    (a : X →* Perm i) (b : Y →* Perm j)

def productAction : X × Y →* Perm (i+j) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (a.prodMap b))

theorem productAction_injective (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (productAction a b) :=
  finSumFinEquiv.permCongrHom.injective.comp (Equiv.Perm.sumCongrHom_injective.comp
    (ha.prodMap hb))

end

def ambient (x : Presented d m s k n G Q) : Numbered (m+m) (m+m) (G × G) where
  action := productAction x.cover x.cover
  injective := productAction_injective _ _ x.faithful x.faithful
  gens := productGenerators x.generators x.generators
  generated := by rw [listGroup_product,x.generated,Subgroup.top_prod_top]
  classBound := GammaHat.of_injective _ (productAction_injective _ _ x.faithful x.faithful)
    (GammaHat.perm (by simp))

def joint (x : Presented d m s k n G Q) :=
  productAction x.numbered.action (MonoidHom.id (Perm n))

theorem joint_injective (x : Presented d m s k n G Q) : Function.Injective (joint x) :=
  productAction_injective _ _ x.numbered.injective Function.injective_id

def source := productGenerators A.generators B.generators

theorem source_eq : listGroup (A.source B) = A.group.prod B.group := by
  rw [source,listGroup_product,A.generated,B.generated]

theorem source_mem (g : G × G) : g ∈ RightSet (listGroup (A.source B)) 1 ↔
    g.1 ∈ A.group ∧ g.2 ∈ B.group := by
  rw [mem_rightSet,inv_one,mul_one,A.source_eq]
  rfl

def original : Lifts (both x) (listGroup (A.source B)) :=
  Lifts.compute (ambient x).action (productAction (joint x) (joint x))
    (ambient x).injective (productAction_injective _ _ (joint_injective x) (joint_injective x))
    (both x) (A.source B)

theorem original_length : (A.original B).kernel.length ≤
    A.generators.length + B.generators.length +
      (((s+n)+(s+n))+(m+m))*((m+m)+((s+n)+(s+n))) := by
  have h : (A.source B).length = A.generators.length + B.generators.length := by
    simp [source,productGenerators]
  rw [← h]
  exact Lifts.kernelList_length _ _ (ambient x).injective _ _

end GI.Faithful.Linked.Presented.Side
