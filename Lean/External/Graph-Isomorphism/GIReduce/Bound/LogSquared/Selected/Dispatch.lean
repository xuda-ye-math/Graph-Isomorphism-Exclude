module

public import GIReduce.Bound.LogSquared.Stages.Assemble
public import GIReduce.Bound.LogSquared.Focused.Diagonal
public import GIReduce.Abelian.Preliminary.Quartic.Match.Lift

@[expose] public section

/-!
# The selected matching stage with the short equalizer

The same allowance covers both the test and the conversion back to
the original chart. No auxiliary edge is used by this stage.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Selected
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open Focused
universe v z

variable {G Q H : Type} [Group G] [Group Q] {d m s k n a work calls N W w u : ℕ}
    {j : Internal d} {R : Frame j} {c : Rules}
    {B : Branch.{v,z,0}} {x : B.Node}
    (go : B.Calls (reply (F := R) (c := c) (w := w) (u := u)) x)
    (T : TablesAt R c w u N work calls)
    (V : Capacity R c w u N a Q) (hn : W^42 ≤ N)
    (D : Paired d m s k n G Q) (hw : D.width^3 ≤ W)
    (hc : GammaHat d G) (hr : ∀ i, Nat.card (D.B.fiber i) ≤ a)
    (left right : Perm n) (fee : ℕ)

def cost (W fee work : ℕ) := fee + Route.effort W W fee work + fee

def dispatch (good : Answer H → Prop) (decode : Answer G → Answer H)
    (reject : D.test ≠ true → good none)
    (sound : ∀ b, values b = D.B.equalizer left right → good (decode b)) :
    Fragment go (Answer H) good True 0 0 (cost W fee work) (Route.count W W calls) := by
  letI := D.faithful.decidableEq
  by_cases h : D.test = true
  · let p := Diagonal.run T V hn D hw hc hr h left right fee
    let L : Fragment go (Answer G) (fun b => values b = D.B.equalizer left right)
        True 0 0 (fee + Route.effort W W fee work) (Route.count W W calls) :=
      Fragment.terminal go p
        (fun f _ => Diagonal.correct T V hn D hw hc hr h left right fee f)
        (fun f _ => (Diagonal.price T V hn D hw hc hr h left right fee f).1)
        (fun f _ => (Diagonal.price T V hn D hw hc hr h left right fee f).2)
    exact L.finish decode fee sound
  refine Fragment.terminal go (.charge fee (.done none))
    (fun _ _ _ => reject h) ?_ (fun _ _ => Nat.zero_le _)
  intro f _
  rw [Query.localCost,Query.localCost,add_zero]
  exact Nat.le_add_left _ _

end GI.LogSquared.Wide.Selected
end
