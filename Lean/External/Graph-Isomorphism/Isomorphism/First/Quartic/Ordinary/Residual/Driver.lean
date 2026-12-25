module

public import Isomorphism.First.Quartic.Ordinary.Residual.Relabel

@[expose] public section

/-!
# From one local routine to the complete mixed trace

Only a node reached from the chosen root has to be implemented.
Each recursive call is priced once per occurrence in the local log.
The well-founded recursion is exactly the recursion of the program.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Tasks

universe u v

variable {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}

inductive Reach (P : B.Program R) (f : ∀ z, R z) (root : B.Node) : B.Node → Prop where
  | root : Reach P f root root
  | next {x} (parent : Reach P f root x) (y : B.Child x) (used : y ∈ P.trace x f) :
      Reach P f root (B.next x y)

namespace Wire

variable (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) {k d fee : ℕ} {code : Block}

def Executes (x : B.Node) (k d : ℕ) (code : Block) (fee : ℕ) : Prop :=
  Trace k d code (W.input x) (W.result P f x)
    (((P.execute x).requests f).map (W.pair f)) (P.count f x * fee)

theorem step (x : B.Node) (h : W.Local P f x k d code (W.input x) fee)
    (children : ∀ y ∈ P.trace x f, W.Executes P f (B.next x y) k d code fee) :
    W.Executes P f x k d code fee := by
  obtain ⟨l,n,run,hn,hc,he⟩ := h
  rw [Executes, ← he, ← W.log P f x fee]
  refine Trace.node (W.mapped P f x fee run) ?_ ?_ ?_
  · intro a ha flag
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    cases z with
    | inr => contradiction
    | inl y =>
      apply children y
      rw [← hc]
      exact List.mem_filterMap.mpr ⟨_,hz,rfl⟩
  · intro a ha flag
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    cases z with
    | inl => contradiction
    | inr => exact ⟨rfl,rfl⟩
  rw [charge, hc, P.unfold_count x f, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right hn _

theorem execute (root : B.Node)
    (localRun : ∀ x, Reach P f root x → W.Local P f x k d code (W.input x) fee) :
    W.Executes P f root k d code fee := by
  suffices ∀ x, Reach P f root x → W.Executes P f x k d code fee from this root .root
  intro x
  induction x using B.wellFounded.induction with
  | h x ih =>
    intro hx
    exact W.step P f x (localRun x hx) (fun y hy => ih _ (B.step x y) (.next hx y hy))

end Wire

end GI.Quartic.OrdinaryRAM
