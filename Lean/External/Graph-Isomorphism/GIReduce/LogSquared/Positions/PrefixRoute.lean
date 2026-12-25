module

public import GIReduce.LogSquared.Positions.PrefixBundle

@[expose] public section

/-!
# Restricting the external span and light inputs to the reached branches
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

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)

def cosetEq {T : Type} [DecidableEq T] : DecidableEq (GeneratorCoset T) :=
  Function.Injective.decidableEq (f := fun c => (c.generators,c.rep))
    (by rintro ⟨g,v⟩ ⟨t,a⟩ he; cases he; rfl)

abbrev initialList :=
  initial D (D.subgroup s).subtype (D.presentation h s).actual
    (D.presentation h s).actual_top h.slots

abbrev liveNames := nameReps D (D.subgroup s).subtype (D.presentation h s).actual
abbrev liveBranches (B J : Short A w u r) :=
  sections D (namedMap D (D.subgroup s).subtype) B J (initialList D h s)

abbrev Source :=
  ∀ t ∈ liveNames D h s, ∀ B J, ∀ q ∈ liveBranches D h s B J,
    Bundle D (namedMap D (D.subgroup s).subtype) (D.context M) x y (ones D (D.context M) x)
      t.val B J q (D.pulled M).disjoint

variable (src : Source D M h s x y)

def route (t : D.subgroup s) (B J : Short A w u r)
    (q : GeneratorCoset (naming D (D.subgroup s).subtype)) :
    Supply D (namedMap D (D.subgroup s).subtype) (D.context M) x y t.val B J q :=
  let _ := cosetEq (T := naming D (D.subgroup s).subtype)
  if ht : t ∈ liveNames D h s then
    if hq : q ∈ liveBranches D h s B J then
      unpack D (namedMap D (D.subgroup s).subtype) (D.context M) x y (ones D (D.context M) x)
        t.val B J q (D.pulled M).disjoint (src t ht B J q hq)
    else none
  else none

theorem route_ok :
    Provided D M h s x y (ones D (D.context M) x) (route D M h s x y src) := by
  intro t ht B J q hq
  rw [route,dite_eq_left ht,dite_eq_left hq]
  exact unpack_supplies D _ _ _ _ _ _ _ _ _ _ _

variable [Finite F] {c e : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
  (basis : Basis (Fin e) (ZMod c) F)

def reduceScalar : (D.node M h s b x y).Result :=
  fromComparisons D M h main s b x y (ones D (D.context M) x) (route D M h s x y src)
    basis (route_ok D M h s x y src)

end Chart

end Mixed
end GI.LogSquared.Positions
end

