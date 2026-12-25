module

public import Isomorphism.SingleExponential.Chief.Render.Base
public import Isomorphism.SingleExponential.Chief.Render.Color
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Indexed

@[expose] public section

/-!
# The outer movement and local multipliers on subgroup generators
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V]
    (r : z.Row) (g : (z.atom r).group) (u : (z.atom r).subgroup)

def mappedWord : (z.atom r).table.AmbientAt := (z.evalCell r g).D.map u

theorem mapped_outer : (z.mappedWord r g u).val.outer = (z.atom r).outer u := rfl

theorem mapped_multipliers :
    (z.mappedWord r g u).val.base = Sum.elim
      (fun b => (z.atom r).multiplier u ((z.atom r).previousSlot u b)) (fun _ => 1) := rfl

theorem mapped_base (a : (z.atom r).Address) :
    (z.mappedWord r g u).val.base a = (z.atom r).baseValue u a := by
  rw [z.mapped_multipliers]
  cases a <;> rfl

end Point

namespace Parsed

variable (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
    (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
include h s hu

attribute [local irreducible] Point.mappedWord Frame.Chief.AtomRow.outer Frame.Chief.AtomRow.baseValue

omit s in
theorem memberOuter (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    Sites Γ z r (fun i => ((z i).mappedWord (r i) (g i) (u i)).val.outer (a i)) :=
  Spectral.At.congr (h.moved u hu a ha) (fun i =>
    congrArg (fun p : Equiv.Perm _ => p (a i)) ((z i).mapped_outer (r i) (g i) (u i)).symm)

theorem memberBase (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    LocalAt Γ z r a
      (fun i => ((z i).mappedWord (r i) (g i) (u i)).val.base (a i)) :=
  Spectral.At.congr (h.baseAt s u hu a ha) (fun i => ((z i).mapped_base (r i) (g i) (u i) (a i)).symm)


end Parsed

namespace Parsed

private def Shifts (Γ : Context α) (x : α → Cell) (w : ∀ i, (x i).Y.ambient) : Prop :=
  ∀ a : ∀ i, (x i).X, Site Γ x a →
    Site Γ x (fun i => (w i).val.outer (a i)) ∧ Entry Γ x a (fun i => (w i).val.base (a i))

private theorem ofShifts {x : α → Cell} {w : ∀ i, (x i).Y.ambient}
    (g : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      Shifts Δ (x ∘ e) (fun i => w (e i))) : Motion Γ x w where
  outer inc a ha := (g inc a ha).1
  base inc a ha := (g inc a ha).2

theorem gensAt {m : α → ℕ} {xs : ∀ i, List (Perm (m i))}
    (s : PermList Γ xs) (inc : Inclusion Γ Δ e) :
    PermList Δ (fun i => xs (e i)) := Word.weaken s inc

private theorem tableAt {m : α → ℕ} {x : ∀ i, Perm (m i)}
    (s : Scan.Table Γ x) (inc : Inclusion Γ Δ e) :
    Scan.Table Δ (fun i => x (e i)) := Word.weaken s inc

variable (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
    (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
include h s hu

attribute [local irreducible] Point.mappedWord Frame.Chief.AtomRow.outer Frame.Chief.AtomRow.baseValue

private theorem shifted :
    Shifts Γ (fun i => (z i).evalCell (r i) (g i))
      (fun i => (z i).mappedWord (r i) (g i) (u i)) :=
  fun a ha => ⟨h.memberOuter g u hu a ha,h.memberBase s g u hu a ha⟩

set_option maxHeartbeats 600000 in
theorem memberMotion :
    Motion Γ (fun i => (z i).evalCell (r i) (g i))
      (fun i => (z i).mappedWord (r i) (g i) (u i)) := by
  apply ofShifts
  intro β Δ e inc
  have q := gensAt s inc
  have v := tableAt hu inc
  exact (h.weaken inc).shifted q (fun i => g (e i)) (fun i => u (e i)) v

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
