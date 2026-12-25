module

public import Isomorphism.LogSquared.StackRAM.Replay
public import Isomorphism.First.Quartic.Ordinary.Residual.Driver

@[expose] public section

/-!
# From typed mixed calls to a stack path

A label stands for either a child or a physical question. Both
projections of the same ordered list are checked. In particular
a list of visited children alone cannot certify a physical trace.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

open GI.Tasks
universe u v
variable {B : Branch.{u,v,0}} {Q : Type} {A : Q → Type}
    (W : Wire B A) (P : B.Program A) (f : ∀ q, A q)
    {x root : B.Node} {R : Rule} {M : ℕ}

def atNode (x : B.Node) (l : List (Wire.Label B Q x)) :=
  l.map fun z => (W.ask x z,W.reply P f x z)

theorem call_script (l : List (Wire.Label B Q x)) :
    script (l.map (W.call P f x 1)) = atNode W P f x l := by
  rw [script,List.map_map,atNode]
  apply List.map_congr_left
  intro z _
  cases z <;> rfl

def Describes (x : B.Node) (l : List (Wire.Label B Q x)) : Prop :=
  l.filterMap Sum.getLeft? = P.trace x f ∧
  l.flatMap (Wire.requests P f x) = (P.execute x).requests f

def Visited (R : Rule) (M : ℕ) (x : B.Node) : Prop :=
  (W.input x).length ≤ M ∧ (W.result P f x).length ≤ M ∧
  ∃ l, Describes P f x l ∧ R (W.input x) (atNode W P f x l) (W.result P f x)

def Runs (R : Rule) (M : ℕ) (x : B.Node) : Prop :=
  Executes R M (W.input x) (W.result P f x)
    (((P.execute x).requests f).map (W.pair f)) (P.count f x)

theorem one_node (here : Visited W P f R M x)
    (children : ∀ y ∈ P.trace x f, Runs W P f R M (B.next x y)) :
    Runs W P f R M x := by
  obtain ⟨hx,hy,l,⟨hc,he⟩,ok⟩ := here
  rw [Runs,← he,← W.log P f x 1]
  rw [← call_script] at ok
  apply execute ok hx hy
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    cases z with
    | inr => exact ⟨by intro h; contradiction,fun _ => ⟨rfl,rfl⟩⟩
    | inl y =>
      refine ⟨fun _ => ?_,by intro h; contradiction⟩
      have ht : y ∈ P.trace x f := by
        rw [← hc]
        exact List.mem_filterMap.mpr ⟨_,hz,rfl⟩
      simp only [Wire.call,Nat.mul_one]
      exact children y ht
  rw [weight,W.charge,hc,Nat.mul_one,P.unfold_count x f]

theorem from_root (seen : ∀ x, Reach P f root x → Visited W P f R M x) :
    Runs W P f R M root := by
  suffices ∀ x, Reach P f root x → Runs W P f R M x from this root .root
  intro x
  induction x using B.wellFounded.induction with
  | h x ih =>
    intro hx
    exact one_node W P f (seen x hx) fun y hy => ih _ (B.step x y) (.next hx y hy)

end GI.LogSquared.Feedback.Stack
end
