module

public import GIReduce.Bound.LogSquared.VectorEntry.Service
public import GIReduce.Bound.LogSquared.Stages.Linear
public import GIReduce.Abelian.Types.Ordinary.Quartic.Bounds
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Entry

@[expose] public section

/-!
# Comparison and probe with inherited mass and local order
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable {hd : 5 ≤ d} (L : Principal.Packet R e hd)

abbrev address (X : Tariff.Auxiliary.{i}) (s : Principal.Question L.item L.live)
    (h : Track.Reaches R e s.state) : (Track.family R e (Stages.jobs R e hd X)).Node :=
  .inr (.inr (.inl (Stages.replace L s h)))

theorem atMass (X : Tariff.Auxiliary.{i}) (s : Principal.Question L.item L.live)
    (h : Track.Reaches R e s.state) :
    (Track.family R e (Stages.jobs R e hd X)).mass (address L X s h) = s.state.mass :=
  congrArg (Nat.cast : ℕ → ℝ) s.mass.symm

variable (fee : ℕ) (hf : fee ≤ work)
    (V : Service R e (Stages.jobs R e hd X) c l t work calls)

def comparison (a : L.item.task.Label L.frame) (x y : GI.FiniteAlgebra.Solvable.part a)
    (h : Track.Reaches R e (show Principal.Question L.item L.live from (.compare a x y)).state) (go : Stages.Route L X c l t (.compare a x y) h) :
    Wide.Action go work calls := by
  let w : Principal.Question L.item L.live := .compare a x y
  let A := L.item.task.comparisonInput L.frame L.item.inside L.live L.exact a
  have eq : A.profile = w.state :=
    L.item.task.comparison_profile L.frame L.item.inside L.live L.exact a
  exact solve (address L X w h) go fee hf V _ A
    (L.item.task.comparison_bounds L.frame a L.extent)
    (L.item.task.comparison_sourced L.frame a L.extent)
    (L.item.task.comparison_roots_bound L.frame L.item.inside L.live L.exact a
      L.extent)
    (eq.symm ▸ h)
    ((congrArg Mixed.State.mass eq).le.trans
      ((L.item.task.compare_local L.frame L.item.inside L.live a).trans
        (Nat.mul_le_mul_left 2 L.order)))
    (congrArg Mixed.State.label eq.symm)
    ((atMass L X w h).trans (congrArg (fun s : Mixed.State => (s.mass : ℝ)) eq.symm))
    x y (fun a => a) (fun _ hs hc => ⟨hs,hc⟩)

def probe (a : L.item.task.Label L.frame) (h : Track.Reaches R e (show Principal.Question L.item L.live from (.probe a)).state) (go : Stages.Route L X c l t (.probe a) h) :
    Wide.Action go work calls := by
  let w : Principal.Question L.item L.live := .probe a
  let A := L.item.task.kernelInput L.frame L.item.inside L.live a
  have eq : A.profile = w.state :=
    L.item.task.kernel_profile L.frame L.item.inside L.live a
  let one := (1 : (GI.Abelian.Types.component a).operators)
  exact solve (address L X w h) go fee hf V _ A
    (L.item.task.kernel_bounds L.frame a L.extent)
    (L.item.task.probe_sourced L.frame a L.extent)
    (L.item.task.kernel_roots_bound L.frame L.item.inside L.live a L.extent)
    (eq.symm ▸ h)
    ((congrArg Mixed.State.mass eq).le.trans
      ((L.item.task.probe_local L.frame L.item.inside L.live a).trans
        (Nat.mul_le_mul_left 2 L.order)))
    (congrArg Mixed.State.label eq.symm)
    ((atMass L X w h).trans (congrArg (fun s : Mixed.State => (s.mass : ℝ)) eq.symm))
    one one (fun a => a) (fun _ hs hc => ⟨hs,hc⟩)

end GI.LogSquared.Wide.VectorEntry
end
