module

public import Isomorphism.LogSquared.QuotientRAM.Step
public import GIMachine.First.Image.Locate
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-! # A bounded scan retaining only the current short lift -/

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

def word (k : ℕ) := (Codec.permutation m).list.put ((stage c k).gens.map (act c))

open GI.RAM.Quartic.Aligned.Common

def output := Codec.nat.put (length c) ++ fields
  (List.ofFn (fun j : Fin (length c + 1) => word c j.val))

open GI.RAM.First.Quartic.Inflation.Affine

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (h : Explicit.Wire.Given Γ z)

include h

theorem visible (k : α → ℕ) (hk : Num Γ k) :
    PermList Γ (fun i => (stage (z i) (k i)).gens.map (act (z i))) := by
  let q := fun i j => word (z i) j
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun w => q w.1 w.2)
  let inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have old : PermList Δ (fun w => (stage (z w.1) w.2).gens.map (act (z w.1))) :=
    Word.input Δ none
  have move : Word Δ (fun w => q w.1 (w.2+1)) := by
    apply Word.congr (step (lift h inc) (fun w => stage (z w.1) w.2) old)
    intro w
    simp only [q,word,next]
  have square := (h.degree.mul h.degree).congr (fun i => (pow_two (n i)).symm)
  have size : ∀ i j, j ≤ k i → (q i j).length ≤ Atom.Probe.space (n i) ((n i)^2) := by
    intro i j _
    apply Atom.Probe.list_size
    rw [List.length_map]
    simpa only [Fintype.card_fin] using (stage (z i) j).short
  exact Word.iterate (v := q) (base h) hk move (Atom.Probe.space_num h.degree square) size

theorem count : Num Γ (fun i => length (z i)) := by
  let s := fun i => n i ^ 2 + 1
  have hs : Num Γ s := ((h.degree.mul h.degree).add (Num.const Γ 1)).congr
    (fun _ => by simp only [s,pow_two])
  let f := fun i => (⟨length (z i),Nat.lt_succ_of_le (short (z i))⟩ : Fin (s i))
  refine firstFin hs (p := fun i j => (stage (z i) j.val).group = ⊤) ?_ f
    (fun i => last (z i)) (fun i _ hj => before (z i) hj)
  let inc : Inclusion Γ (Γ.bindFin s) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact terminal (lift h inc) (fun w => stage (z w.1) w.2.val)
    (visible (lift h inc) _ (Num.finIndex Γ s))

theorem output_word : Word Γ (fun i => output (z i)) := by
  let s := fun i => length (z i)+1
  let inc : Inclusion Γ (Γ.bindFin s) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have k := count h
  have rows := visible (lift h inc) _ (Num.finIndex Γ s)
  exact k.put.append (Fields.tabulate (n := s) (f := fun i j => word (z i) j.val)
    (k.add (Num.const Γ 1)) rows)

end GI.LogSquared.QuotientChief
end
