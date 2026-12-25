module

public import GIReduce.Bound.LogSquared.Affine.Diagonal
public import GIReduce.Bound.LogSquared.Chief.Test

@[expose] public section

/-!
# Pulling the diagonal answer back to the full cover

There is at most one short string comparison. Paired sifting
restores all kernel generators, even for the zero target.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}

namespace Rows
variable (R : Rows w m)
open GI.FiniteAlgebra.Transport Equiv
variable (L : ∀ v u, LinearAnswer N v u)

variable [DecidableEq P] (K : Cyclic.Block)

def meet (b : GeneratorCoset (Perm (Fin (width m)))) :=
  let z := Short.query (N.image R.diagonal) b
  (Short.ambient (width m)).recover (Chief.test K z R.two)

omit [DecidableEq P] in
theorem meet_exact (b : GeneratorCoset (Perm (Fin (width m)))) :
    answers (R.meet K b) = (R.diagonal '' N.all.solutions) ∩ b.solutions := by
  rw [← N.image_eq]
  exact (Short.ambient _).recover_exact _ _ _ (Chief.good K _ R.two)

def pull (b : GeneratorCoset (Perm (Fin (width m)))) :=
  (N.lifts R.diagonal).pullAnswer 1 (R.meet K b)

theorem pull_exact (b : GeneratorCoset (Perm (Fin (width m)))) :
    answers (R.pull K b) = R.diagonal ⁻¹' b.solutions := by
  have he := R.meet_exact K b
  have ht := (N.lifts R.diagonal).pullAnswer_exact 1 (R.meet K b)
    (he.le.trans Set.inter_subset_left)
  change answers (R.pull K b) = N.all.solutions ∩ R.diagonal ⁻¹' answers (R.meet K b) at ht
  rw [ht,he,N.all_eq,Set.univ_inter]
  ext g
  exact ⟨fun h => h.2,fun h => ⟨⟨g,Set.mem_univ _,rfl⟩,h⟩⟩

def result := (R.allowed L).bind (R.pull K)

theorem correct (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    answers (R.result L K) = x.solutions := by
  rw [← R.exact L hs hn,result]
  cases R.allowed L with
  | none => rfl
  | some b => exact R.pull_exact K b

def reply (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) : x.Reply :=
  x.finish (R.result L K) (R.correct L K hs hn)

end Rows
end GI.LogSquared.Affine
