module

public import Isomorphism.First.Caller.Adjusted.Interface
public import GIMachine.First.Adjusted.Program

@[expose] public section

/-!
# The stabilizer table and its return map on the machine

Both programs use only the numbered data. The sole validity hypothesis
on descent ensures that reading a cell through the embedding inverse
is exact. No exactness promise about the answer is needed on return.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.Tables GI.RAM GI.RAM.First.Adjusted
open GI.Faithful (Numbered)

namespace Adjust

variable {G : Type} [Group G] {s d a : ℕ}
    {R : Numbered d s G} {t : Tables.Input G} (x : Tables.Residual R t a)

def down : Forward :=
  ⟨s,x.degree,First.Blocks.raw R x.p x.a x.c x.u,
    columns x.scope.base x.action,of_residual x⟩

def up (z : Answer x.acting) : Back :=
  ⟨s,x.degree,First.Blocks.raw R x.p x.a x.c x.u,
    z.map (GeneratorCoset.project x.scope.base.action)⟩

theorem down_output (hx : x.Valid) : (down x).output = adjustOutput x := by
  have he : adjusted (First.Blocks.raw R x.p x.a x.c x.u) =
      fun i j => (x.restricted i j).map (GeneratorCoset.project x.scope.base.action) :=
    funext fun i => funext fun j => (x.restricted_project hx i j).symm
  rw [Forward.output, Forward.result, down]
  dsimp only
  rw [he]
  rfl

theorem up_output (z : Answer x.acting) : (up x z).output = backOutput x z := by
  rw [backOutput, x.restore_project]
  rfl

theorem price {A B e b n : ℕ} (hA : A ≤ B) (he : e ≤ b) :
    A * (n+1)^e ≤ B * (n+2)^b :=
  Nat.mul_le_mul hA ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (by omega) he))

end Adjust

def adjust : Adjust := Classical.choice (by
  obtain ⟨P,A,e,hP⟩ := Forward.program_exists
  obtain ⟨Q,B,b,hQ⟩ := Back.program_exists
  refine ⟨P,Q,fun _ => A+B,max e b,?_,?_⟩
  · intro k G _ s d a R t x hx u _ hh
    have h := hP k (Adjust.down x) u hh
    rw [Adjust.down_output x hx] at h
    exact h.mono (Adjust.price (Nat.le_add_right A B) (le_max_left e b))
  · intro k G _ s d a R t x z u _ hh
    have h := hQ k (Adjust.up x z) u hh
    rw [Adjust.up_output] at h
    exact h.mono (Adjust.price (Nat.le_add_left B A) (le_max_right e b)))

end GI.Graph.FirstPlans.Frame.Layers
