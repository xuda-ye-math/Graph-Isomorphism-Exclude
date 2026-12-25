module

public import Isomorphism.LogSquared.QuotientRAM.MapRead
public import GIMachine.Quartic.Binary.Division
public import Isomorphism.First.Quartic.Ordinary.Order.Width

@[expose] public section

/-! # Computing the exact binary order of a permutation quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Orders

open GI.Quartic.Large.Linear.Engine.Order Morphism
variable {α : Type} {Γ : Context α} {n : α → ℕ} {u : ∀ i, Cover (Fin (n i))}

theorem list_order (u : ∀ i, Cover (Fin (n i))) (s : ∀ i, List (u i).group)
    (hn : Num Γ n) (hs : PermList Γ (fun i => (s i).map (u i).group.subtype)) :
    Word Γ (fun i => Binary.code (Nat.card (listGroup (s i)))) := by
  let v := fun i => Morphism.view (u i)
  apply (binary_order v s hn (tables s hs)).congr
  intro i
  exact congrArg Binary.code ((v i).D.order_eq (s i))

theorem order_exact :
    Nat.card (listGroup c.generators) / Nat.card (listGroup c.relations) =
      Nat.card c.denote := by
  rw [c.generated,c.denominator_generated,Subgroup.card_top,← c.order,
    Nat.mul_div_cancel_left _ Nat.card_pos]

theorem order_word (h : Explicit.Wire.Given Γ u) :
    Word Γ (fun i => Binary.code (Nat.card (u i).denote)) := by
  have large := list_order u (fun i => (u i).generators) h.degree h.gens
  have small := list_order u (fun i => (u i).relations) h.degree h.relations
  exact (Binary.div large small).congr fun i => congrArg Binary.code (order_exact (u i))

theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)),
      RunsIn p (QuotientChief.input c) (Binary.code (Nat.card c.denote))
        (((QuotientChief.input c).length+2)^b) := by
  have claim : CoreRAM.Polynomial (fun q : Task => QuotientChief.input q.2)
      (fun q => Binary.code (Nat.card q.2.denote)) := by
    apply CoreRAM.polynomial
    intro α Γ e h
    exact order_word (read (z := fun i => (e i).2) h)
  obtain ⟨p,b,run⟩ := claim
  exact ⟨p,b,fun m c => run ⟨m,c⟩⟩

end Orders

end GI.LogSquared.QuotientChief
end
