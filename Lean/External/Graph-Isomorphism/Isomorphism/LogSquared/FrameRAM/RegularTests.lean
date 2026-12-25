module

public import Isomorphism.LogSquared.FrameRAM.RegularBook

@[expose] public section

/-! # Reduce the complete frame test to the two local action tables -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions

namespace Numbered
variable (p : α → Node) {d : ∀ i, RegularOrder (p i).v.P.T (p i).Y}

abbrev ink (d : ∀ i, RegularOrder (p i).v.P.T (p i).Y) :=
  ∀ i, Letters (targets p d i) (d i).sites

def testVector {I : Type} {T : I → Type} [∀ j, Group (T j)]
    (L : Local T) (j : I) (t : T j) (x : L.V j) := t ∈ (L.act j).vectors.stabilizer x

def testForm {I : Type} {T : I → Type} [∀ j, Group (T j)]
    (L : Local T) (j : I) (t : T j) (x : Dual (L.E j) (L.V j)) :=
  t ∈ (Movement.dual (L.act j)).vectors.stabilizer x

theorem testForm_comap {I : Type} {T : I → Type} [∀ j, Group (T j)] {H Y : Type}
    [Group H] (L : Local T) (f : H →* Full T Y) (g : H) (x : (named L f).Forms) :
    testForm L x.1 ((f g).1 x.1) x.2 ↔ g ∈ (named L f).atForm x := by
  change ((L.act x.1).act ((f g).1 x.1)⁻¹).dualMap x.2 = x.2 ↔
    ((L.act x.1).act ((f g⁻¹).1 x.1)).dualMap x.2 = x.2
  rw [map_inv]
  rfl

structure Tables (Γ : Formula.Context α) (d : ∀ i, RegularOrder (p i).v.P.T (p i).Y)
    (c : ink p d) : Prop where
  primal : Letters.Lengths Γ (fun i => (d i).sites) (fun i => (c i).vec)
  dual : Letters.Lengths Γ (fun i => (d i).sites) (fun i => (c i).dual)
  identity : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (p (e i)).v.P.I, Num Δ (fun i => Roster.rank (d (e i)).sites (j i)) →
    Num Δ (fun i => Roster.rank ((d (e i)).labels (j i)) 1)
  vector : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ v : ∀ i, (targets p d (e i)).axes.Vectors,
      Num Δ (fun i => Roster.rank (d (e i)).sites (v i).1) →
      Num Δ (fun i => Roster.rank ((c (e i)).vec (v i).1) (v i).2) →
    ∀ t : ∀ i, (p (e i)).v.P.T (v i).1,
      Num Δ (fun i => Roster.rank ((d (e i)).labels (v i).1) (t i)) →
      Num Δ (fun i => bit (testVector (p (e i)).v.P.L (v i).1 (t i) (v i).2))
  form : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ v : ∀ i, (targets p d (e i)).axes.Forms,
      Num Δ (fun i => Roster.rank (d (e i)).sites (v i).1) →
      Num Δ (fun i => Roster.rank ((c (e i)).dual (v i).1) (v i).2) →
    ∀ t : ∀ i, (p (e i)).v.P.T (v i).1,
      Num Δ (fun i => Roster.rank ((d (e i)).labels (v i).1) (t i)) →
      Num Δ (fun i => bit (testForm (p (e i)).v.P.L (v i).1 (t i) (v i).2))

theorem readBook (h : RegularOrder.Read Γ d) {c : ink p d} (t : Tables p Γ d c) :
    Book.Read Γ (fun i => (c i).book) := by
  apply Letters.Checks.read
  refine ⟨t.primal,t.dual,?_,?_⟩
  · intro β Δ e inc g hg v j x
    let f := fun i => (p (e i)).v.q.incl (g i)
    have z := (h.pull inc).atIdentity f hg (fun i => (v i).1) j (t.identity inc _ j)
    exact t.vector inc v j x (fun i => (f i).1 (v i).1) z
  intro β Δ e inc g hg v j x
  let f := fun i => (p (e i)).v.q.incl (g i)
  have z := (h.pull inc).atIdentity f hg (fun i => (v i).1) j (t.identity inc _ j)
  apply (t.form inc v j x (fun i => (f i).1 (v i).1) z).congr
  intro i
  exact congrArg bit (propext (testForm_comap (p (e i)).v.P.L (p (e i)).v.q.incl (g i) (v i)))

end Numbered

end Node

end GI.LogSquared.FrameRAM
end
