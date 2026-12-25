module

public import GIReduce.LogSquared.Positions.TreeMembership

@[expose] public section

/-!
# Pointwise stabilizers give both projection kernels even for correlated labels
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open Discrepancy
variable {S : Type} [Group S] (f : S →* HeavyProduct D) (hi : Function.Injective f)

attribute [local instance] productEq

def labelDomain := domain D ((assignment D).comp f)
  (((heavyCore D).subtype_injective.comp (coordinates D).symm.injective).comp hi)

def pins (B : Finset (Heavy A w u)) :=
  B.toList.map (fun i => D.lifted.identityPoint i.val)

theorem fixed_pin (i : Heavy A w u) (g : S) :
    (labelDomain D f hi).ρ.act (D.lifted.identityPoint i.val) g = D.lifted.identityPoint i.val ↔
      f g i = 1 := by
  change assignment D (f g) ∈ D.lifted.mixedAction.stabilizer (D.lifted.identityPoint i.val) ↔ _
  rw [← D.lifted.mixed_idle]
  change assignment D (f g) ∈ idle D.lifted.action i.val ↔ _
  rw [idle_iff,← product_idle,productNamed,heavy_idle]
  exact and_iff_right (assignment_fixed D (f g) i)

variable [Fintype ι] [DecidableEq S] (s : List S) (hs : listGroup s = ⊤)
    (B : Finset (Heavy A w u))

def freeze := (labelDomain D f hi).reduce ((labelDomain D f hi).pointwise (pins D B) s)

theorem freeze_count :
    (freeze D f hi s B).length ≤ Fintype.card D.lifted.Point ^ 2 :=
  (labelDomain D f hi).reduce_bound _

include hs in
theorem freeze_iff (g : S) :
    g ∈ listGroup (freeze D f hi s B) ↔ ∀ i ∈ B, f g i = 1 := by
  rw [freeze,Service.Domain.reduce_eq,Service.Domain.pointwise_iff,hs,
    and_iff_right (Subgroup.mem_top _)]
  simp only [pins,List.mem_map,Finset.mem_toList,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,fixed_pin]

include hs in
theorem inside_eq : listGroup (freeze D f hi s B) = (Discrepancy.inside (atLabel D f) B).ker := by
  ext g
  rw [freeze_iff D f hi s hs,MonoidHom.mem_ker]
  exact ⟨fun he => funext (fun i => he i i.property),fun he i hi => congrFun he ⟨i,hi⟩⟩

include hs in
theorem outside_eq :
    listGroup (freeze D f hi s Bᶜ) = (Discrepancy.outside (atLabel D f) (1 : S →* Unit) B).ker := by
  ext g
  rw [freeze_iff D f hi s hs,MonoidHom.mem_ker]
  exact ⟨fun he => Prod.ext (funext (fun i => he i (Finset.mem_compl.mpr i.property))) rfl,
    fun he i hi => congrFun (congrArg Prod.fst he) ⟨i,Finset.mem_compl.mp hi⟩⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

