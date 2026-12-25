module

public import Isomorphism.LogSquared.InnerRAM.Exposure
public import GIMachine.First.Direct.Mask.Majority
public import GIMachine.First.Cap.Log

@[expose] public section

/-! # Collecting all bits of the exposed action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



theorem rebuild (x : Bits) :
    (List.ofFn fun k : Fin x.length => decide (Query.value.read x k.val)) = x := by
  apply List.ext_getElem
  · exact List.length_ofFn
  intro i hi hi'
  rw [List.getElem_ofFn,Query.read,List.drop_eq_getElem_cons hi']
  simp [List.getElem?_eq_getElem hi']

variable {α : Type} {Γ : Context α} {n : α → ℕ} {u : ∀ i, Cover (Fin (n i))}
    [∀ i, Nontrivial (u i).denote] (h : Explicit.Wire.Given Γ u)

include h

omit [∀ i, Nontrivial (u i).denote] in
theorem expand (k : α → ℕ) :
    Explicit.Wire.Given (Γ.bindFin k) (fun i => u i.1) :=
  ⟨h.degree.liftFin k,h.gens.liftFin k,h.relations.liftFin k⟩

theorem select (C : General.Selector) (k : α → ℕ) (hk : Num Γ k)
    (y : ∀ i, (E (u i)).A)
    (ok : ∀ i, C.chosen (E (u i)) (k i) (y i)) :
    Scan.Table Γ (fun i => (v (u i)).act ((E (u i)).lift (y i))) :=
  General.select C (fun i => v (u i)) (fun i => (u i).generators)
    (fun i => (u i).generated) (fun i => (u i).project)
    (fun i => (u i).project_surjective) (fun i => (u i).relations)
    (fun i => (u i).denominator_generated.trans (u i).ker_project.symm) k y ok
    h.degree (Morphism.tables _ h.gens) (Morphism.tables _ h.relations) hk

theorem read (q : Query) (k : α → ℕ) (hk : Num Γ k) :
    Num Γ (fun i => bit (q.read (word (u i)) (k i))) := by
  have tab := select h (ask q) k hk
    (fun i => marker q (w (u i)) (E (u i)).gens (E (u i)).generated (k i))
    (fun _ => rfl)
  have den := Morphism.tables (fun i => (u i).relations) h.relations
  apply (bit_not (den.member tab h.degree)).congr
  exact fun i => congrArg bit (propext (detect (u i) q (k i)))

theorem words : Word Γ (fun i => word (u i)) := by
  let m := fun i => (n i + 2)^6 + 1
  have hm : Num Γ m :=
    (Cap.fixed_power (h.degree.add (Num.const _ 2)) 6).add (Num.const _ 1)
  let k := fun i => (word (u i)).length
  have len : Num Γ k := firstFin (p := fun i t => k i = t.val) hm
    (read (expand h m) .endOf _ (Num.finIndex Γ m))
    (fun i => ⟨k i,Nat.lt_succ_of_le (length (u i))⟩) (fun _ => rfl)
    (fun _ _ lt => lt.ne')
  exact (Direct.Mask.bits (p := fun i t => Query.value.read (word (u i)) t.val) len
    (read (expand h k) .value _ (Num.finIndex Γ k))).congr (fun _ => rebuild _)

end GI.LogSquared.InnerRAM
end
