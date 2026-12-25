module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Rectangle

@[expose] public section

/-!
# Leaves and selectors of the restriction interpreter

A terminal is a row rectangle and one point of the original layer.
The selector removes the frame around the point. All names in the
other two cases are already stored in the serialized profile.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

open GI.RAM.First.Quartic.Restriction (rect envelope)
open GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack (Fresh Return)

structure Leaf (p : Problem) where
  M : Subgroup p.H
  K : Subgroup p.H
  j : Fin p.n
  fix : M ≤ p.ρ.stabilizer j
  detect : K ⊓ p.ρ.stabilizer j ≤ M
  I : Type
  J : Type
  L : Side p.H I
  B : Side p.H J
  c : Grid p.H I J
  small : Small p.x.s c

namespace Leaf

variable {p : Problem} (z : Leaf p)

def point : Point z.M z.K := ⟨p.n,p.ρ,z.j,z.fix,z.detect,p.m,p.σ,p.P⟩

def task := z.point.solve p.S p.x.r p.x.t p.hd z.L z.B z.c
def output := wire p (z.task.run p.x.f)
def log := z.task.requests p.x.f
def input := pair (header p) (pair (Codec.nat.put z.j.val) (rect p.base z.L z.B z.c))

def enter := rule (I := Leaf) (fun _ => input) (fun _ t => .done t.output) (fun _ => log)

def Solver : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Problem), Access Γ v → Live Γ v →
    ∀ f : ∀ i, Leaf (v i), (∀ i q, q ∈ (f i).log → (v i).active q) →
    Num Γ (fun i => (f i).j.val) →
    Word Γ (fun i => rect (v i).base (f i).L (f i).B (f i).c) →
    Plays Γ (fun i => (v i).x.visible (f i).task) (fun i => (f i).output)

theorem ready (solver : Solver) : Ready enter := by
  apply ready_rule
  intro α Γ p k port f t active h ht
  obtain ⟨index,table⟩ := readPair (readPair h).2
  have j : Num Γ (fun i => (f i).j.val) :=
    index.headField.congr (fun i => by simpa using field_zero (f i).j.val [])
  exact Stack.returned (solver p k port f active j table) ht

end Leaf

def enter : Instructions := prepare Fresh.input Fresh.tagged
  (fun p => LabelStack.branch (LabelStack.branch (Refining.enter p) (Grouping.enter p))
    (Leaf.enter p))

def finish : Instructions := prepare Return.input Return.tagged
  (fun p => LabelStack.branch (Gather.finish p) (Grouping.Resume.finish p))

def steps : Instructions := fun p => scanner (enter p) (finish p)

theorem ready (solver : Leaf.Solver) : Ready steps := by
  unfold steps
  apply Ready.scan
  · apply ready_prepare Fresh.expose
    apply Ready.choose
    · apply Ready.choose
      · exact @Refining.ready
      exact @Grouping.ready
    exact @Leaf.ready solver
  · apply ready_prepare Return.expose
    apply Ready.choose
    · exact @Gather.ready
    exact @Grouping.Resume.ready

theorem point_enter {p : Problem} (t : Leaf p) :
    enter p (envelope p.base t.L t.B t.c (header p) (LabelScheme.pointWord t.j.val))
      (.done t.output) t.log :=
  ⟨⟨header p,0,Codec.nat.put t.j.val,rect p.base t.L t.B t.c⟩,rfl,t,rfl,rfl,rfl⟩

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

