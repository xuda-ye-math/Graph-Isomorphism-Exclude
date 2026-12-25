module

public import GIReduce.Bound.LogSquared.Wide.Support

@[expose] public section

/-!
# A presentation made from the two input cosets alone
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}

variable (a b : GeneratorCoset G)

def joint := listGroup (letters a ++ letters b)

theorem joint_le (K : Subgroup G) :
    joint a b ≤ K ↔ a.solutions ⊆ (K : Set G) ∧ b.solutions ⊆ (K : Set G) := by
  rw [joint,listGroup_append,sup_le_iff,supports,supports]

theorem covered : a.solutions ⊆ (joint a b : Set G) ∧ b.solutions ⊆ (joint a b : Set G) :=
  (joint_le a b _).mp le_rfl

def numbered (R : Numbered D s G) : Numbered D s (joint a b) where
  action := R.action.comp (joint a b).subtype
  injective := R.injective.comp (joint a b).subtype_injective
  gens := Service.fullList _ (letters a ++ letters b) rfl
  generated := Service.fullList_eq _ _ _
  classBound := R.classBound.subgroup _

def left := restrict (joint a b) a (covered a b).1
def right := restrict (joint a b) b (covered a b).2

theorem recover (z : Option (GeneratorCoset (joint a b)))
    (hz : (GeneratorCoset.interpret z).solutions =
      (left a b).solutions ∩ (right a b).solutions) :
    (GeneratorCoset.interpret (extend (joint a b) z)).solutions =
      a.solutions ∩ b.solutions :=
  extend_exact _ _ (covered a b).1 _ (covered a b).2 z hz

variable (μ : G →* H)

def visible := (μ.comp (joint a b).subtype).rangeRestrict

theorem visible_ker :
    (visible a b μ).ker = μ.ker.subgroupOf (joint a b) := by
  ext x
  exact ⟨fun h => congrArg Subtype.val (MonoidHom.mem_ker.mp h),
    fun h => MonoidHom.mem_ker.mpr (Subtype.ext h)⟩

theorem visible_full (ha : μ.ker ≤ listGroup a.generators)
    (hb : μ.ker ≤ listGroup b.generators) :
    (visible a b μ).ker ≤ listGroup (left a b).generators ∧
    (visible a b μ).ker ≤ listGroup (right a b).generators := by
  rw [visible_ker,left,right]
  simp only [restrict,Service.liftList_eq]
  exact ⟨fun _ hx => ha hx,fun _ hx => hb hx⟩

theorem kernel_inside (ha : μ.ker ≤ listGroup a.generators) : μ.ker ≤ joint a b :=
  ha.trans ((listGroup_cons_le _ _ _).mp ((supports a _).mpr (covered a b).1)).2

end GI.LogSquared.Wide
