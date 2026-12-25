module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Emits

@[expose] public section

/-!
# Interpreting the three possible component answers
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Refinement

namespace Reduction

open RefinementRAM

namespace Arena

variable {w : Site} {t : w.Prepared} {r : t.Ready} {P : Prop} {c : ℕ}
    (a : Arena t r P) (s : a.States)

def interpret (e : IsSemisimpleRing s.P.coeff) (b : IsSemisimpleRing s.R.coeff) :
    Result (a.part s e b) c → a.Step s c
  | .task x => .finish (.stop (.inl x))
  | .right v d => .lower (s.cutRight v d) (s.right_drop v d)
  | .left v d => .lower (s.cutLeft v d) (s.left_drop v d)

end Arena

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    {P : α → Prop} {a : ∀ i, Arena (t i) (r i) (P i)}
    {s : ∀ i, (a i).States}

theorem AtArena.interpret (h : AtArena f Γ w d t r a) (run : Loaded Γ w s)
    (e : ∀ i, IsSemisimpleRing (s i).P.coeff) (b : ∀ i, IsSemisimpleRing (s i).R.coeff)
    (z : ∀ i, Result ((a i).part (s i) (e i) (b i)) c)
    (hz : Delivered f Γ w (fun i => (a i).part (s i) (e i) (b i)) z) :
    Emits f Γ w t r a s (fun i => (a i).interpret (s i) (e i) (b i) (z i)) := by
  let m i := (a i).interpret (s i) (e i) (b i) (z i)
  apply hz (fun g => Emits f (Γ.reindex g) (w ∘ g) (fun i => t (g i)) (fun i => r (g i))
    (fun i => a (g i)) (fun i => s (g i)) (fun i => m (g i)))
  · exact fun _ p hp yes no => Emits.branch p hp yes no
  · intro β g x eq ok
    refine Emits.finish (run.reindex g) (fun i => .stop (.inl (x i))) ?_
      (Report.task (h.reindex g).record.packet x (fun _ => rfl) ok)
    exact fun i => congrArg ((a (g i)).interpret (s (g i)) (e (g i)) (b (g i))) (eq i)
  · intro β g v l eq ok
    refine Emits.lower (fun i => (s (g i)).cutRight (v i) (l i))
      (fun i => (s (g i)).right_drop (v i) (l i)) ?_
      ((run.reindex g).onRight (h.reindex g).base v l ok)
    exact fun i => congrArg ((a (g i)).interpret (s (g i)) (e (g i)) (b (g i))) (eq i)
  · intro β g v l eq ok
    refine Emits.lower (fun i => (s (g i)).cutLeft (v i) (l i))
      (fun i => (s (g i)).left_drop (v i) (l i)) ?_
      ((run.reindex g).onLeft (h.reindex g).base v l ok)
    exact fun i => congrArg ((a (g i)).interpret (s (g i)) (e (g i)) (b (g i))) (eq i)

end Reduction

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
