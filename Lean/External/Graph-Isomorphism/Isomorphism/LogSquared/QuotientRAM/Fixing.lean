module

public import Isomorphism.LogSquared.QuotientRAM.Calculus

@[expose] public section

/-! # Pointwise stabilizers on input point lists, including the empty list -/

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

namespace Calculus
open GI.Sift

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {s : ∀ i, List (Perm (n i))} (hn : Num Γ n) (hs : PermList Γ s)

include hs in
theorem tables :
    PermList Γ (fun i => (s i).map (domain (n i)).act) := by
  apply Word.congr hs
  intro i
  exact congrArg (Codec.permutation (n i)).list.put (list_act (s i)).symm

theorem plain (a : ∀ i, List (Perm (n i)))
    (h : PermList Γ (fun i => (a i).map (domain (n i)).act)) : PermList Γ a := by
  apply Word.congr h
  intro i
  exact congrArg (Codec.permutation (n i)).list.put (list_act (a i))

include hn hs

theorem fixing (x : ∀ i, List (Fin (n i)))
    (hx : Word Γ (fun i => Codec.nat.list.put ((x i).map Fin.val))) :
    PermList Γ (fun i => fixed (s i) (x i)) := by
  let v := fun i => domain (n i)
  apply plain
  exact Atom.Pointwise.fastPointwise v s x (fun i => List.finRange (n i))
    hn (tables hs) hx (Atom.Pointwise.all_points v hn)

theorem size :
    Word Γ (fun i => Binary.code (Nat.card (listGroup (s i)))) := by
  let v := fun i => domain (n i)
  apply (GI.Quartic.Large.Linear.Engine.Order.binary_order v s hn (tables hs)).congr
  intro i
  exact congrArg Binary.code ((v i).D.order_eq (s i))

end Calculus

end GI.LogSquared.QuotientChief
end
