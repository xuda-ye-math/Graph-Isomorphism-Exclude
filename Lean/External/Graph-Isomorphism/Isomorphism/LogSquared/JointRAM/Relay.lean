module

public import Isomorphism.LogSquared.JointRAM.Enlarge
public import Isomorphism.LogSquared.JointRAM.Decode

@[expose] public section

/-! # Forwarding the two operands and identifying the restored answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.JointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Task
variable (z : Task) (r : Rates)

abbrev direct (q : (z.session r).Request) :=
  Labels.ask z.x.h (Joint.question z.extra q.val) z.room z.x.fee

theorem good (h : ∀ q, Wide.valid q (z.x.X.f q)) (q : (z.session r).Request) :
    q.val.Good (z.session r).s ((z.session r).f q) := by
  apply Joint.restore_good z.extra q.val (Joint.trivial_degree z.x.R z.extra r z.labels.localInput q)
    (z.x.X.output (z.direct r q))
  exact Labels.good z.x.h (Joint.question z.extra q.val) z.room z.x.fee z.x.X.f
    (fun a _ => h a)

variable (w : WreathRequest z.x.X.d (z.x.G × z.extra.group))

abbrev channel : Channel :=
  ⟨z.x.X,z.x.s+z.extra.degree,_,z.enlarged,z.split,Labels.enough z.x.h z.extra z.room,
    (Joint.question z.extra w.overBase).problem⟩

theorem coset (c : GeneratorCoset w.Source) :
    Pullback.coset (Blocks.number (addAuxiliary z.x.R z.extra) w.q) c =
      (z.channel w).input ((c.project w.includeBase).project (Joint.drop z.extra w.overBase)) := by
  unfold Channel.input
  erw [Pullback.coset,Pullback.coset,Meet.project_twice,Meet.project_twice]
  rfl

theorem step : (z.channel w).step =
    (z.session r).script (SessionPort.tag _ w) := by
  exact (List.append_nil (z.channel w).step).symm

theorem response (h : (z.channel w).w.Good (s := (z.channel w).s) (z.channel w).read) :
    (z.channel w).response = (z.session r).response (SessionPort.tag _ w) :=
  (Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian.relay_response
    z.x.R z.extra w.overBase rfl (z.channel w).read h).symm

end Task

end GI.LogSquared.Wide.Wire.JointPlay
end
