module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Bind
public import Isomorphism.LogSquared.RelativeRAM.Table.Suffix

@[expose] public section

/-! # Bounded intersection state on every faithful subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}

def Meets (Γ : Formula.Context α) (x : α → Fiber) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a b : ∀ i, (x (e i)).Value,
      Word Δ (fun i => (x (e i)).reply (a i)) →
      Word Δ (fun i => (x (e i)).reply (b i)) →
      Plays Δ (fun i => (x (e i)).X.log ((x (e i)).meet (a i) (b i)))
        (fun i => (x (e i)).result ((x (e i)).meet (a i) (b i)))

structure Arena (Γ : Formula.Context α) (x : α → Fiber) : Prop where
  degree : Num Γ (fun i => (x i).s)
  gens : PermList Γ (fun i => (x i).D.base.gens.map (x i).D.base.action)

theorem Arena.start (base : Arena Γ x) :
    Word Γ (fun i => (x i).reply (Orbit.start (x i).D.base)) := by
  apply GI.Quartic.TableRAM.shrinkWord (fun i => (x i).D.base)
    (fun i => some (Tables.Input.whole (x i).D.base)) base.degree
  apply ((Word.bit Γ true).append (Word.append base.gens (Scan.Table.identity base.degree))).congr
  intro i
  simp only [ShortRead.Pullback.reply,Tables.Input.whole,Option.map_some,GeneratorCoset.project,map_one]
  rfl

theorem Fiber.compact (x : Fiber) (c : List x.Value) (k : ℕ) :
    (x.result (x.suffix c k)).length ≤ (x.s+2)^7 :=
  Graph.FirstPlans.Frame.Layers.Primitive.display_length x.D.base _
    (VisibleTable.impose_trace x.D x.h x.fee x.X.f x.hi (c.drop (c.length-k))).2.2.1
    (Nat.le_succ _) (Nat.le_add_left _ _)

end GI.LogSquared.Wide.Wire.RelativeRun
end
