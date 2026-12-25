module

public import Isomorphism.LogSquared.AffineRAM.Selection

@[expose] public section

/-! # One uniform control rule for all affine frames of a fixed degree -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
namespace Split
variable (E : Simple K j)
open GI.RAM.First.Quartic.Inflation.Affine
variable {x : α → Positive j} {C : ∀ i, (x i).M.Cut}
    {l : α → Script} {y : α → Bits}
    {a : ∀ i, ((x i).quotient (C i)).x.Reply}

theorem localPlay (h : Inputs Γ (fun i => (x i).toProblem))
    (ok : ∀ i, Local E (x i) (l i) (y i)) :
    Plays Γ l y := by
  obtain ⟨sel,flag⟩ := partition (x := x) h.payload
  apply Plays.cases flag
  · let f := @Subtype.val α (fun i => split (x i))
    choose C hc using fun z : {i // split (x i)} => onFork E _ _ _ (ok (f z)) z.property
    have cut : Word (Γ.reindex f) (fun z => (x (f z)).rowsOf (C z)) :=
      ((sel.reindex f).drop (Num.const _ 1)).congr fun z => (hc z).1
    exact fork (x := fun z => x (f z)) (C := C) (h.payload.reindex f) cut (fun z => (hc z).2)
  · let f := @Subtype.val α (fun i => ¬ split (x i))
    choose hs u e using fun z : {i // ¬ split (x i)} =>
      onLeaf E _ _ _ (ok (f z)) z.property
    have p := E.play (Δ := Γ.reindex f) (fun z => ⟨x (f z),hs z⟩) u
      ⟨h.degree.reindex f,h.scale.reindex f,h.payload.reindex f⟩
    exact (GI.LogSquared.Replay.Splice.prepend [false] p).congr
      (fun z => (e z).1.symm) (fun z => (e z).2.symm)

theorem uniform {d : α → ℕ} (hd : Num Γ d) (hw : Num Γ (fun i => (Scales.mk (d i)).P)) :
    Stack.Uniform Γ (fun i => rule E (d i)) := by
  intro β Δ f inc z l y ok hz
  choose r hr using ok
  exact localPlay E (x := r) ⟨(hd.weaken inc).congr (fun i => (hr i).1.symm),
    (hw.weaken inc).congr (fun i => congrArg (fun t => (Scales.mk t).P) (hr i).1.symm),
    hz.congr (fun i => (hr i).2.1.symm)⟩ (fun i => (hr i).2.2)

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
