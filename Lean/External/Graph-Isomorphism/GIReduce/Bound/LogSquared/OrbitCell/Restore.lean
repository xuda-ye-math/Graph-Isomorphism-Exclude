module

public import GIReduce.Bound.LogSquared.OrbitCell.Solve

@[expose] public section

/-!
# Kernel restoration for every marked query, including an empty answer
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (z : Marker w (w.orbitRep s O))
open GI.Faithful GI.FiniteAlgebra.Transport
variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

open GI.LogSquared.Wide GI.Bound GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.LogSquared.Wide.Track
variable {a u work calls : ℕ} {j : Internal d} {R : GI.Faithful.Ordinary.Frame j}
    {c : Rules} (D : w.Orbit s)
    (Q : Equations.Solution (job s O z hs hn D) R c a u work calls)

def back : Dialogue R c a u N.Clipped :=
  Q.run.bind fun v => .done ⟨entry s O z hs hn D v,entry_short s O z hs hn D v⟩

theorem back_exact (f : Inputs R c a u) (hf : Checks f (back s O z hs hn D Q)) :
    answers ((back s O z hs hn D Q).run f).data = (w.orbitSystem s).table x.target O D := by
  unfold Checks at hf
  rw [back,Query.requests_bind,Query.requests,List.append_nil] at hf
  rw [back,Query.run_bind,Query.run]
  exact entry_exact s O z hs hn D _ (Q.correct f hf)

theorem back_cost (f : Inputs R c a u) :
    (back s O z hs hn D Q).localCost f ≤ work ∧
    ((back s O z hs hn D Q).requests f).length ≤ calls := by
  rw [back,Query.localCost_bind,Query.localCost,Nat.add_zero,
    Query.requests_bind,Query.requests,List.append_nil]
  exact Q.priced f

end GI.LogSquared.Affine.Marker
end
