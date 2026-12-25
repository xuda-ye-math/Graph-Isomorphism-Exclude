module

public import GITheory.Group.Simple.Orbits

@[expose] public section

/-!
# Restriction to a block and extension from the block kernel

The setwise stabilizer acts on its own block, and a fixed point in
the block forces membership in that stabilizer. If the whole block
kernel maps onto a nonabelian simple quotient, its action on one
block suffices to determine the quotient map. A commutator argument
extends the assertion from the block kernel to the setwise stabilizer.
-/

namespace GI

variable {G X T : Type*} [Group G] [Group T]

theorem Simple.kill_of_inf [IsSimpleGroup T] [Group.IsPerfect T] (p : G →* T)
    (D K : Subgroup G) [D.Normal] [K.Normal] (hfull : K.map p = ⊤)
    (hkill : D ⊓ K ≤ p.ker) : D ≤ p.ker := by
  have h := (Subgroup.map_eq_bot_iff _).mpr ((Subgroup.commutator_le_inf D K).trans hkill)
  rw [Subgroup.map_commutator, hfull, Subgroup.commutator_eq_bot_iff_le_centralizer,
    Subgroup.coe_top, Subgroup.centralizer_univ, Simple.center_bot] at h
  exact (Subgroup.map_eq_bot_iff D).mp (bot_unique h)

namespace RightAction

abbrev Block {r : Setoid X} (i : Quotient r) := {x : X // Quotient.mk r x = i}

theorem block_smaller [Finite X] {r : Setoid X} (hne : r ≠ ⊤) (i : Quotient r) :
    Nat.card (Block i) < Nat.card X := by
  let u : Block i → X := Subtype.val
  apply lt_of_le_of_ne (Nat.card_le_card_of_injective u Subtype.val_injective)
  intro he
  have hu := ((Nat.bijective_iff_injective_and_card u).mpr ⟨Subtype.val_injective, he⟩).2
  apply hne
  apply Setoid.eq_top_iff.mpr
  intro x y
  obtain ⟨a, rfl⟩ := hu x
  obtain ⟨b, rfl⟩ := hu y
  exact Quotient.exact (a.property.trans b.property.symm)

namespace Invariant

variable {ρ : RightAction G X} {r : Setoid X} (hr : ρ.Invariant r) (i : Quotient r)

abbrev setwise := (ρ.onBlocks r hr).stabilizer i
abbrev kernel := (ρ.onBlocks r hr).toPerm.ker

theorem kernel_le : hr.kernel ≤ hr.setwise i :=
  fun g hg => ((ρ.onBlocks r hr).ker_iff_fixed g).mp hg i

theorem setwise_of_fix (g : G) (x : Block i) (h : ρ.act x.val g = x.val) : g ∈ hr.setwise i := by
  rw [setwise, mem_stabilizer, ← x.property, onBlocks_mk, h]

def onBlock : RightAction (hr.setwise i) (Block i) where
  act x g := ⟨ρ.act x.val g.val, by
    rw [← onBlocks_mk hr, x.property]
    exact g.property⟩
  act_one x := Subtype.ext (ρ.act_one x.val)
  act_mul x g h := Subtype.ext (ρ.act_mul x.val g.val h.val)

@[simp] theorem onBlock_act (x : Block i) (g : hr.setwise i) :
    ((hr.onBlock i).act x g).val = ρ.act x.val g.val := rfl

def onKernel : RightAction hr.kernel (Block i) :=
  (hr.onBlock i).comap (Subgroup.inclusion (hr.kernel_le i))

theorem joint_kernel (x : hr.kernel)
    (hx : ∀ j, x ∈ (hr.onKernel j).toPerm.ker) : x.val ∈ ρ.toPerm.ker := by
  apply (ρ.ker_iff_fixed _).mpr
  intro y
  let a : Block (Quotient.mk r y) := ⟨y, rfl⟩
  exact congrArg Subtype.val (((hr.onKernel _).ker_iff_fixed x).mp (hx _) a)

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem block_quotient [Finite X] (p : G →* T) (hker : ρ.toPerm.ker ≤ p.ker)
    (hfull : hr.kernel.map p = ⊤) :
    ∃ j, Function.Surjective (p.comp (hr.setwise j).subtype) ∧
      (hr.onBlock j).toPerm.ker ≤ (p.comp (hr.setwise j).subtype).ker := by
  let q := p.comp hr.kernel.subtype
  have hq : Function.Surjective q := by
    intro t
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp (show t ∈ hr.kernel.map p
      from hfull.symm ▸ Subgroup.mem_top _)
    exact ⟨⟨g, hg⟩, rfl⟩
  let f := fun j => (hr.onKernel j).toPerm
  have hk : (⨅ j ∈ (Set.univ : Set (Quotient r)), (f j).ker) ≤ q.ker := by
    intro x hx
    exact hker (hr.joint_kernel x (fun j =>
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx j) (Set.mem_univ _)))
  obtain ⟨j, _, hj⟩ := Simple.factors_kernel q hq f Set.univ Set.finite_univ hk
  let H := hr.setwise j
  let K := hr.kernel.subgroupOf H
  let u := p.comp H.subtype
  let incl := Subgroup.inclusion (hr.kernel_le j)
  have hu : K.map u = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨x, rfl⟩ := hq t
    exact ⟨incl x, x.property, rfl⟩
  refine ⟨j, ?_, Simple.kill_of_inf u _ K hu ?_⟩
  · intro t
    obtain ⟨x, rfl⟩ := hq t
    exact ⟨incl x, rfl⟩
  · intro x hx
    let y : hr.kernel := ⟨x.val, hx.2⟩
    apply hj (show y ∈ (f j).ker from ?_)
    apply ((hr.onKernel j).ker_iff_fixed y).mpr
    exact ((hr.onBlock j).ker_iff_fixed x).mp hx.1

end Invariant

end RightAction

end GI
