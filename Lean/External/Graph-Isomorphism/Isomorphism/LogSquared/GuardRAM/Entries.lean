module

public import GIReduce.Bound.LogSquared.VectorEntry.Entries
public import Isomorphism.LogSquared.GuardRAM.Service
public import Isomorphism.LogSquared.CoreRAM.Site

@[expose] public section

/-! # The two principal vector addresses have distinct points -/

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

variable {H : (Stages.jobs R e hd X).Job → Prop}
variable (fee : ℕ) (hf : fee ≤ work)
    (V : Service R e (Stages.jobs R e hd X) c l t work calls)


theorem safe_comparison (a : L.item.task.Label L.frame) (x y : GI.FiniteAlgebra.Solvable.part a)
    (h : Track.Reaches R e (show Principal.Question L.item L.live from (.compare a x y)).state) (go : Stages.Route L X c l t (.compare a x y) h)
    (ho : L.item.task.Ordered) (safe : SafeService H V)
    {f : Inputs R c l t} (honest : Honest go f) :
    Safe _ H _ ((comparison L fee hf V a x y h go).visits f) := by
  dsimp only [comparison]
  apply safe_solve <;> first | exact safe | exact honest |
    exact (GI.LogSquared.CoreRAM.Site.comparison L ho a x y h).distinct

theorem safe_kernel (a : L.item.task.Label L.frame) (h : Track.Reaches R e (show Principal.Question L.item L.live from (.probe a)).state) (go : Stages.Route L X c l t (.probe a) h)
    (ho : L.item.task.Ordered) (safe : SafeService H V)
    {f : Inputs R c l t} (honest : Honest go f) :
    Safe _ H _ ((probe L fee hf V a h go).visits f) := by
  dsimp only [probe]
  apply safe_solve <;> first | exact safe | exact honest |
    exact (GI.LogSquared.CoreRAM.Site.kernel L ho a h).distinct

end GI.LogSquared.Wide.VectorEntry
end
