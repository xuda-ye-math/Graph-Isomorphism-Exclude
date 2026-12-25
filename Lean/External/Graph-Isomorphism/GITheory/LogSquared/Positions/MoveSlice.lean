module

public import GITheory.LogSquared.Positions.RankBudget
public import GITheory.LogSquared.Positions.Conditions

@[expose] public section

/-!
# Movement on an interval of invariant subspaces
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}

def Preserves (W : Submodule E V) : Prop := ∀ g ∈ Y, ∀ x ∈ W, ρ.act g x ∈ W

def Silent (U W : Submodule E V) : Prop := ∀ g ∈ Y, ∀ x ∈ W, ρ.act g x - x ∈ U

def spanOn (W : Submodule E V) : Submodule E V :=
  Submodule.span E {z | ∃ g ∈ Y, ∃ x ∈ W, ρ.act g x - x = z}

theorem mem_span {g : G} (hg : g ∈ Y) {x : V} (hx : x ∈ W) :
    ρ.act g x - x ∈ spanOn ρ Y W := Submodule.subset_span ⟨g,hg,x,hx,rfl⟩

theorem span_le (D : Submodule E V) : spanOn ρ Y W ≤ D ↔ Silent ρ Y D W := by
  refine ⟨fun h _ hg _ hx => h (mem_span ρ Y hg hx), fun h => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨g,hg,x,hx,rfl⟩
  exact h g hg x hx

theorem span_top : spanOn ρ Y ⊤ = differences ρ Y := by
  exact le_antisymm ((span_le ρ Y _).mpr fun _ hg v _ => difference ρ Y hg v)
    ((differences_le ρ Y _).mpr fun _ hg _ => mem_span ρ Y hg Submodule.mem_top)

theorem span_bot : spanOn ρ Y ⊥ = ⊥ := by
  apply eq_bot_iff.mpr
  apply (span_le ρ Y _).mpr
  rintro g _ x hx
  rw [show x = 0 from hx,map_zero,sub_zero]
  exact Submodule.zero_mem _

theorem silent_step [Group.IsPerfect Y] (h : Silent ρ Y U W) :
    spanOn ρ Y W ≤ spanOn ρ Y U := by
  apply (span_le ρ Y _).mpr
  intro g hg x hx
  let D := spanOn ρ Y U
  let f (a : Y) := ρ.act a.val x - x
  let p : Y →* Multiplicative (V ⧸ D) :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd (D.mkQ (f a))) (by
      intro a b
      change Multiplicative.ofAdd (D.mkQ (f (a*b))) =
        Multiplicative.ofAdd (D.mkQ (f a) + D.mkQ (f b))
      rw [← map_add]
      apply congrArg Multiplicative.ofAdd
      apply (Submodule.Quotient.eq D).mpr
      have ha : f a ∈ U := h _ a.property x hx
      have he : f (a*b) - (f a + f b) = ρ.act b.val (f a) - f a := by
        simp only [f,Subgroup.coe_mul,ρ.act_mul,map_sub]
        abel
      rw [he]
      exact mem_span ρ Y b.property ha)
  have hk := Group.Abelianization.commutator_le_ker p
  rw [Group.IsPerfect.commutator_eq_top] at hk
  have hz : D.mkQ (f ⟨g,hg⟩) = 0 := congrArg Multiplicative.toAdd
    (MonoidHom.mem_ker.mp (hk (Subgroup.mem_top (⟨g,hg⟩ : Y))))
  exact (Submodule.Quotient.mk_eq_zero D).mp hz

end Movement

end GI.LogSquared.Positions
end

