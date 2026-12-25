module

public import Isomorphism.LogSquared.FrameRAM.OrderedResult
public import Isomorphism.LogSquared.FrameRAM.OrderedCells
public import Isomorphism.LogSquared.FrameRAM.PairBound

@[expose] public section

/-! # Generate the exact matrix for one aligned batch from two temporary fields -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet


variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}
    {p : ∀ i, (b i).node.Model} {R : ∀ i, Model.Room (p i)}
    {ys : ∀ i, List (b i).node.Y}

variable (board : Board Γ b l ys) (cuts : Model.Cuts Γ p l) (ready : Model.Ready Γ R)
    (cap : Num Γ (fun i => (b i).costCap))
    (heavy : ∀ i, (b i).Heavy) (earlier : Earlier Γ b)
include board cuts ready cap heavy earlier

theorem Display.populate (h : Display Γ (b := b) D) (w : ∀ i, (b i).Hit) :
    ∃ M : ∀ i, Grid (D i) (w i),
      Cells Γ (b := b) (D := D) (w := w) (fun i => (M i).matrix) := by
  let T := Σ i, Σ y : (b i).Mark, (w i).Column (D i) y
  let e := fun q : T => q.1
  let y := fun q : T => q.2.1
  let j := fun q : T => q.2.2
  let U := fun q => name (D (e q)) (y q)
  let J := fun q => ones (j q).val
  let Ω := ((Γ.reindex e).adjoin U).adjoin J
  have inc : Inclusion Γ Ω e := ⟨fun k => some (some k),fun _ _ => rfl⟩
  have m : Word Ω U := Word.input Ω (some none)
  have n : Num Ω (fun q => (j q).val) := Word.input Ω none
  have a := Display.ordered (b := b ∘ e) (l := fun q => l (e q))
    (D := fun q => D (e q)) (w := fun q => w (e q)) (x := y) (h.pull inc) m j n
  obtain ⟨r,hr⟩ := a.result (p := fun q => p (e q)) (R := fun q => R (e q))
    (board.pull inc) (Model.Cuts.pull (p := p) (l := l) cuts inc)
    (Model.Ready.pull (p := p) (R := R) ready inc)
    (cap.weaken inc) (fun q => heavy (e q)) (earlier.pull inc)
  have v := a.restore (fun q => (r q).result) hr
  let M : ∀ i, Grid (D i) (w i) := fun i => ⟨fun x k => r ⟨i,x,k⟩⟩
  refine ⟨M,?_⟩
  intro β Δ f sub x hx k hk
  apply hx.letWord
  let W := fun i => name (D (f i)) (x i)
  apply (show Word (Δ.adjoin W) (fun i => ones (k i).val) from
    hk.ones.pull id some (fun _ _ => rfl)).letWord
  apply v.pull (Δ := (Δ.adjoin W).adjoin (fun i => ones (k i).val))
    (fun i => ⟨f i,x i,k i⟩) (Option.map (Option.map sub.port))
  rintro (_ | (_ | key)) i
  · rfl
  · rfl
  · exact sub.value key i

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
