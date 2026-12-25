module

public import GIMachine.Quartic.Solvable.Derivation.Bounds

@[expose] public section

/-!
# Exposing one branch of a certified trace

A job keeps its endpoints and its two bounds. Unfolding a trace
selects a valid rule for these endpoints and, on a branch, two
certified subjobs. The rule's link is reconstructed from their
endpoints, so the continuation is tied to the exact child reply.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Derivation

structure Job (R : Rule → Prop) : Type 1 where
  room : ℕ
  rank : ℕ
  input : Bits
  output : Bits
  trace : Trace R room rank input output

namespace Job

variable {R : Rule → Prop}

def link (p : Job R × Job R) : Link := ⟨p.1.input,p.1.output,p.2.input⟩

structure View (x : Job R) where
  call : Option (Job R × Job R)
  valid : R ⟨x.input,x.output,call.map link⟩
  branch : ∀ y z, call = some (y,z) →
    y.rank + z.rank + 2 ≤ x.rank ∧ y.room ≤ x.room ∧ z.room ≤ x.room ∧ z.output = x.output

theorem view_exists (x : Job R) : Nonempty (View x) := by
  obtain ⟨room,n,input,output,t⟩ := x
  cases t with
  | @leaf f _ v _ _ e _ =>
    refine ⟨⟨none,?_,fun _ _ h => by contradiction⟩⟩
    change R ⟨f.input,f.output,none⟩
    rw [← e]
    exact v
  | @branch f l _ i j v _ _ e u w h =>
    let y : Job R := ⟨room,i,l.first,l.response,u⟩
    let z : Job R := ⟨room,j,l.resume,f.output,w⟩
    refine ⟨⟨some (y,z),?_,?_⟩⟩
    · change R ⟨f.input,f.output,some l⟩
      rw [← e]
      exact v
    intro a b eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨h,le_rfl,le_rfl,rfl⟩

noncomputable def view (x : Job R) : View x := Classical.choice x.view_exists

noncomputable def rule (x : Job R) : Rule := ⟨x.input,x.output,x.view.call.map link⟩

theorem valid (x : Job R) : R x.rule := x.view.valid

end Job

end GI.RAM.First.Quartic.Inflation.Solvable.Derivation
