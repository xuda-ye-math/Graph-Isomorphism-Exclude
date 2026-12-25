module

public import Isomorphism.LogSquared.QuotientRAM.Scan
public import Isomorphism.LogSquared.QuotientRAM.Quotient
public import Isomorphism.LogSquared.CoreRAM.Polynomial

@[expose] public section

/-! # Polynomial chief series for arbitrary permutation sections -/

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

open GI.RAM.Quartic.Aligned.Common

def input :=
  Codec.nat.put m ++ ((Codec.permutation m).list.put (c.generators.map c.group.subtype) ++
    (Codec.permutation m).list.put (c.relations.map c.group.subtype))

def reply (k : ℕ) (s : ℕ → List c.group) :=
  Codec.nat.put k ++ fields (List.ofFn fun i : Fin (k+1) =>
    (Codec.permutation m).list.put ((s i.val).map c.group.subtype))

/-- The lists include the denominator, then the full inverse images of
successive terms of the quotient series, ending with the entire cover. -/
def Correct (k : ℕ) (s : ℕ → List c.group) : Prop :=
  k ≤ m^2 ∧ ∃ U : ℕ → Subgroup c.denote, ∃ hn : ∀ j, (U j).Normal,
    U 0 = ⊥ ∧ U k = ⊤ ∧
    (∀ j, j ≤ k → (s j).length ≤ m^2 ∧
      listGroup (s j) = (U j).comap c.project ∧ listGroup ((s j).map c.project) = U j) ∧
    ∀ j, j < k → @ChiefStep _ _ (U j) (U (j+1)) (hn j) (hn (j+1))

theorem exact_levels : Correct c (length c) (fun j => (stage c j).gens) := by
  refine ⟨short c,level c,normalLevel c,first c,top c,?_,fun _ hj => quotient_step c hj⟩
  intro j _
  exact ⟨(stage c j).short.trans (Nat.pow_le_pow_left (Fintype.card_fin m).le _),
    (stage c j).generated.trans (full c j).symm,generated c j⟩

abbrev Task := Σ m, Cover (Fin m)

theorem read {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (h : Word Γ (fun i => input (z i))) :
    Explicit.Wire.Given Γ z := by
  unfold input at h
  obtain ⟨d,s⟩ := readNat h
  obtain ⟨g,r⟩ := Explicit.Wire.readList s
  exact ⟨d,g,r⟩

theorem measured :
    CoreRAM.Polynomial (fun q : Task => input q.2) (fun q => output q.2) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  exact output_word (read (z := fun i => (e i).2) h)

/-- No simplicity hypothesis, small abelian section bound or restriction
on the composition factors occurs in the input contract. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)),
      ∃ (k : ℕ) (s : ℕ → List c.group), Correct c k s ∧
        RunsIn p (input c) (reply c k s) (((input c).length+2)^b) := by
  obtain ⟨p,b,run⟩ := measured
  exact ⟨p,b,fun m c => ⟨_,_,exact_levels c,run ⟨m,c⟩⟩⟩

end GI.LogSquared.QuotientChief
end
