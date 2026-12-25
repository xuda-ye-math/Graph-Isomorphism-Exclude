module

public import GIReduce.LogSquared.Positions.ChartSource

@[expose] public section

/-!
# Recording precisely the active light arrows of a supported action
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
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable (B : Finset (Light A w u))

abbrev Record := ∀ x : B, D.lifted.locals (A.color x.val.val) × Light A w u

def record (g : (light D η).range) : Record D B :=
  fun x => (⟨g.val.base x.val,by
    obtain ⟨h,hh⟩ := g.property
    rw [← hh]
    exact D.lifted.local_mem (η h) x.val.val⟩,g.val.outer x.val)

theorem record_inj (hm : ∀ g, η g ∈ batch D B) :
    Function.Injective (record D η B) := by
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ he
  have idle (a : S) (x : Light A w u) (hx : x ∉ B) :
      (light D η a).outer x = x ∧ (light D η a).base x = 1 := by
    have hn : x.val ∉ region B :=
      fun h => hx ((Finset.mem_filter.mp h).2 x.property)
    have ht := (within_iff _ _ _).mp (hm a).1 x.val hn
    exact ⟨Subtype.ext ht.1,ht.2⟩
  apply Subtype.ext
  apply Wreath.ext
  · funext x
    by_cases hx : x ∈ B
    · exact congrArg (fun v => v.1.val) (congrFun he ⟨x,hx⟩)
    exact (idle g x hx).2.trans (idle h x hx).2.symm
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ B
  · exact congrArg Prod.snd (congrFun he ⟨x,hx⟩)
  exact (idle g x hx).1.trans (idle h x hx).1.symm

end Chart

end Mixed
end GI.LogSquared.Positions
end

