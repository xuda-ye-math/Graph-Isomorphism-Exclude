module

public import Isomorphism.First.Caller.Active.Run
public import GIMachine.First.Affine.Control.Dispatch

@[expose] public section

/-!
# Branches with an explicit leading bit

Both alternatives use the same request port. The selected block sees
the remaining input, with the bit already removed, and its full log
is the log of the branch.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Run

open GI.RAM GI.RAM.First.Sweep GI.RAM.Formula GI.RAM.First.Affine.Control

universe v

variable {ι : Type v} {B : ι → Base} {x y : ι → Bits} {l : ∀ i, List (B i).Request}

theorem onFlag (flag : ι → Bool)
    (yes : Run (fun i : {j // flag j = true} => B i.val)
      (fun i => x i.val) (fun i => y i.val) (fun i => l i.val))
    (no : Run (fun i : {j // flag j = false} => B i.val)
      (fun i => x i.val) (fun i => y i.val) (fun i => l i.val)) :
    Run B (fun i => flag i :: x i) y l := by
  obtain ⟨u,yes⟩ := yes
  obtain ⟨v,no⟩ := no
  refine ⟨max u v,fun deg k hk => ?_⟩
  obtain ⟨a,f,hf,ha⟩ := yes deg k (by omega)
  obtain ⟨b,g,hg,hb⟩ := no deg k (by omega)
  refine ⟨split a b,_,(Poly.const 3).add (hf.add hg),?_⟩
  intro i n hn hx s hs
  rw [List.length_cons] at hx
  refine split_run (flag i) (x i) ?_
  cases e : flag i
  · exact (hb ⟨i,e⟩ n hn (by change (x i).length ≤ n; omega) s hs).mono (Nat.le_add_left ..)
  · exact (ha ⟨i,e⟩ n hn (by change (x i).length ≤ n; omega) s hs).mono (Nat.le_add_right ..)

end GI.Graph.FirstPlans.Frame.Layers.Active.Run
