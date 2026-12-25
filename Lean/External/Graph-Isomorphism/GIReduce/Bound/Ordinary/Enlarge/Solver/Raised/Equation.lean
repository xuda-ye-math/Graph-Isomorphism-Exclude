module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Top

@[expose] public section

/-!
# Only the active equations use mixed callbacks

The branch test agrees with the original elementary request.
For a top it issues the root-scoped query. The other branch is
the already typed active equation with the original interval.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

universe n i

variable {B : GI.Tasks.Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Raised

open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {k : ℕ} {hd : 5 ≤ d}


variable {go} (T : TopService R F c hd k work calls)
    (A : ∀ z : F.Equation hd k, GI.Tasks.Branch.Fragment go
      z.Reply z.Good z.Inside 0 z.mass work calls)
    (y : Call F hd k)

def chooseEquation (w : Elementary.Branch y.request.task F) :
    GI.Tasks.Branch.Fragment go w.Reply w.Good
      (y.Inside (F.partSlice (some false)) F.leftover) 0 (Nat.clog 2 y.order) work calls := by
  cases w with
  | top t =>
    exact GI.Tasks.Branch.Fragment.terminal go (T.run y t) (fun f _ => T.valid y t f)
      (fun f _ => (T.priced y t f).1) (fun f _ => (T.priced y t f).2)
  | active z ha => exact A ⟨y,ha,z⟩

def TopService.resolve :
    GI.Tasks.Branch.Fragment go y.Reply y.Good
      (y.Inside (F.partSlice (some false)) F.leftover) 0 (Nat.clog 2 y.order) work calls :=
  chooseEquation T A y y.request.branch

end Raised

end GI.Faithful.Ordinary.Frame
