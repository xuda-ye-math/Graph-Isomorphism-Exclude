module

public import Isomorphism.LogSquared.QuotientRAM.Dispatch

@[expose] public section

/-! # A computed branch and the matching factor request, with no advice bit -/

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

open GI.Tables.Fixed GI.ChiefStep
namespace Dispatch

def packet (j : ℕ) :=
  Codec.nat.put m ++ ((Codec.permutation m).list.put (c.generators.map c.group.subtype) ++
    (word c j ++ word c (j+1)))

def response (j : ℕ) := Codec.nat.put (bit (comm c j)) ++ packet c j

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (h : Explicit.Wire.Given Γ z) (j : ∀ i, Fin (length (z i)))
    (hj : Num Γ (fun i => (j i).val))

theorem test_map {G : Type} [Group G] (f : G →* Perm m) (hf : Function.Injective f)
    (l s : List G) :
    listGroup (NormalList.commutators (s.map f) (s.map f)) ≤ listGroup (l.map f) ↔
    listGroup (NormalList.commutators s s) ≤ listGroup l := by
  rw [← Atom.Grow.commutators_map,listGroup_map,listGroup_map,
    Subgroup.map_le_map_iff_of_injective hf]

include h hj

theorem flag : Num Γ (fun i => bit (comm (z i) (j i).val)) := by
  let A := fun i => factor (z i) (j i)
  have u : PermList Γ (fun i => (A i).upper.map (act (z i))) :=
    visible h _ (hj.add (Num.const _ 1))
  have l : PermList Γ (fun i => (A i).lower.map (act (z i))) := visible h _ hj
  apply ((u.commutators u h.degree).included l h.degree).congr
  intro i
  exact congrArg bit (propext ((test_map (act (z i)) Subtype.val_injective
    (A i).lower (A i).upper).trans (criterion (z i) (j i))))

theorem supplied : Word Γ (fun i => response (z i) (j i).val) := by
  have l := visible h _ hj
  have u := visible h _ (hj.add (Num.const _ 1))
  exact (flag h j hj).put.append
    (h.degree.put.append (Word.append h.gens (Word.append l u)))

end Dispatch

end GI.LogSquared.QuotientChief
end
