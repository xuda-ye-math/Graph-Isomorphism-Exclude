module

public import GITheory.LogSquared.Positions.MixedPrice

@[expose] public section

/-!
# An induced linear action on a stable set of light positions
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open GI.FiniteAlgebra GI.Position GI.Position.WreathAction Module
variable {G U X : Type} [Group G] [Group U] {f : G →* Wreath U X}

structure Band (f : G →* Wreath U X) where
  E : Type
  V : Type
  [field : Field E]
  [add : AddCommGroup V]
  [module : Module E V]
  [finiteE : Finite E]
  [finiteV : Finite V]
  cells : Finset X
  closed : ∀ g x, (f g).outer x ∈ cells ↔ x ∈ cells
  localAction : LinearRight E U V

attribute [instance] Band.field Band.add Band.module Band.finiteE Band.finiteV
namespace Band
variable (B : Band f)

abbrev space := B.cells → B.V

def shift (g : G) (x : B.cells) : B.cells :=
  ⟨(f g).outer x.val,(B.closed g _).mpr x.property⟩

theorem shift_inj (g : G) : Injective (B.shift g) :=
  fun _ _ he => Subtype.ext ((f g).outer.injective (congrArg Subtype.val he))

def action : LinearRight B.E G B.space where
  act g :=
    { toFun := fun v x => B.localAction.act ((f g).base (B.shift g x).val) (v (B.shift g x))
      map_add' := fun v w => funext fun x => map_add _ (v _) (w _)
      map_smul' := fun c v => funext fun x => map_smul _ c (v _) }
  act_one v := by
    funext x
    simp [shift,B.localAction.act_one]
  act_mul g h v := by
    funext x
    simp [shift,B.localAction.act_mul]

theorem apply (g : G) (v : B.space) (x : B.cells) :
    B.action.act g v x =
      B.localAction.act ((f g).base (B.shift g x).val) (v (B.shift g x)) := rfl

end Band
end Mixed

end GI.LogSquared.Positions
end

