module

public import Isomorphism.LogSquared.VectorRAM.Routes

@[expose] public section

/-! # Read the routing test and replay exactly the selected alternative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Motion
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000


open VectorEntry
open Jobs.VectorRAM
open GI.LogSquared.CoreRAM (Packet)

variable {E : Test e} (main : GI.CFSG) (showEnds : Shows E)
    {x : α → Host e} (h : Host.Shown Γ x)
    {q : α → Jobs.Transport.Query} {l : α → Script} {y : α → Bits}
    (r : ∀ i, Route E (x i) (q i) (l i) (y i))
    (active : ∀ i, ¬(q i).trivial) (hw : Word Γ (fun i => (q i).word))

include h r active hw

theorem packet : GI.LogSquared.CoreRAM.Packet Γ q := by
  have hr := fun i => (r i).data (active i)
  exact ⟨fun i => (hr i).1.symm ▸ (x i).x.hd,active,fun i => (hr i).2,
    h.degree.congr (fun i => (hr i).1.symm),
    h.scale.congr (fun i => congrArg (fun d => (Scales.mk d).P) (hr i).1.symm),hw⟩

include main

theorem divided (g : ∀ i, Core.Divides (q i)) : Plays Γ l y := by
  choose s hs hl hy using fun i => (r i).blocks (active i) (g i)
  have eq : q = fun i => (s i).parent := funext hs
  subst q
  have p := packet h r active hw
  have w := p.cuts main (fun i => (s i).r) (fun i => (s i).selected)
  have input : WideSplit.Input Γ s := ⟨Jobs.Transport.Data.of_word hw,w⟩
  exact input.plays.congr (fun i => (hl i).symm) (fun i => (hy i).symm)

include showEnds

theorem undivided (g : ∀ i, ¬Core.Divides (q i)) : Plays Γ l y := by
  choose v hv ok using fun i => (r i).stops (active i) (g i)
  have eq : q = fun i => (v i).q := funext hv
  subst q
  have p := packet h r active hw
  exact showEnds x h v l y ok hw (p.lifts main (fun i => (v i).core) (fun i => (v i).chosen))

theorem selected : Plays Γ l y := by
  apply Plays.cases ((packet h r active hw).tag main)
  · exact divided main (h.reindex Subtype.val) (fun i => r i.val)
      (fun i => active i.val) (hw.reindex Subtype.val) (fun i => i.property)
  · exact undivided main showEnds (h.reindex Subtype.val) (fun i => r i.val)
      (fun i => active i.val) (hw.reindex Subtype.val) (fun i => i.property)

omit h r active hw in
theorem reads : Reads (rule E) := by
  intro α Γ x h w l y ok hw
  choose q eq valid using ok
  have word := hw.congr eq
  have data := Jobs.Transport.Data.of_word (X := q) word
  apply Plays.cases data.trivial
  · refine (Plays.done (data.trivialReply.reindex Subtype.val)).congr ?_ ?_
    · exact fun i => ((valid i.val).empty i.property).1.symm
    · exact fun i => ((valid i.val).empty i.property).2.symm
  · exact selected main showEnds (h.reindex Subtype.val) (fun i => valid i.val)
      (fun i => i.property) (word.reindex Subtype.val)

end GI.LogSquared.Wide.Wire.Payload.Motion
end
