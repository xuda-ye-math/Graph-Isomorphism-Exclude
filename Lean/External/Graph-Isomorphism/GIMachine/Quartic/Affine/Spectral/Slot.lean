module

public import GIMachine.Quartic.Affine.Spectral.Fourth
public import GIMachine.Quartic.Affine.Scalars.Lifts
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.LineOrder

@[expose] public section

/-!
# Ambient lift matrices and the section prime of a single slot
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

variable {α : Type} {Γ : Context α} {n : α → ℕ} {r : ∀ i, Fin (n i)}

theorem At.fin (h : At Γ (fun i => List.finRange (n i)) r) :
    Num Γ (fun i => (r i).val) := by
  obtain ⟨j,hj,e⟩ := h
  exact hj.congr fun i => by simpa using congrArg Fin.val (e i)

theorem At.ofFin (h : Num Γ (fun i => (r i).val)) :
    At Γ (fun i => List.finRange (n i)) r :=
  ⟨fun i => Fin.cast List.length_finRange.symm (r i),h,fun i => by simp⟩

end GI.RAM.Quartic.Spectral

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra Image
open GI.Vector.Coordinates.Decompose.Effective GI.RAM.Quartic.Spectral

variable {α : Type} {Γ : Context α} {m : α → ℕ}
variable {p d : α → ℕ} [∀ a, Fact (p a).Prime] {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a)) (C : ∀ a, (M a).Chief)
    (j : ∀ a, (C a).otherSlots) (ha : ∀ a, 2 ≤ (C a).nativeDim (j a).val)
    (lo : PermList Γ (fun a => ((C a).lower (j a).val).gens.map (u a)))
    (hi : PermList Γ (fun a => ((C a).upper (j a).val).gens.map (u a)))

include h C

theorem ambientLength : Num Γ (fun a => (M a).ambientRows.length) :=
  (h.nativeChart C).size.congr fun _ => List.length_finRange.symm

include v lo hi

theorem lineCount : Num Γ (fun a => (C a).lineCount (j a)) := by
  have s := h.slotSize v C (fun a => (j a).val) lo hi
  exact ((s.mul s).mul (s.mul s)).congr fun a => by
    rw [Frame.Chief.lineCount,show 4 = 2 + 2 from rfl,pow_add,sq]

include ha

theorem sectionPrime :
    Num Γ (fun a => Nat.minFac ((C a).nativeDim (j a).val ^ 2)) := by
  have s := h.slotSize v C (fun a => (j a).val) lo hi
  exact First.Atom.Prime.factor ((s.mul s).congr (fun _ => (sq _).symm)) fun a =>
    pow_pos (Nat.zero_lt_of_lt (ha a)) _

theorem liftMatrix {k : ∀ a, (C a).quotientSlot (j a).val}
    (hk : At Γ (fun a => (C a).slotOrder (j a).val) k) :
    Spectral.Table Γ (fun a => (C a).scalarBasis) (fun a => (M a).ambientRows)
      (fun a => (C a).slotMatrix (j a).val (ha a) (k a)) := by
  obtain ⟨l,hl,eq⟩ := hk
  apply Spectral.Table.make (h.scalarBasis C) (h.ambientLength C)
  intro β Δ e inc r s hr hs
  have t := (h.pull e inc.port inc.value).liftEntry
    (fun z => v (e z)) (fun z => C (e z)) (fun z => j (e z)) (fun z => ha (e z))
    (Word.weaken lo inc) (Word.weaken hi inc) (k := fun z => l (e z)) (hl.weaken inc)
    (r := r) (s := s) (At.fin hr) (At.fin hs)
  apply t.congr
  intro z
  rw [eq]

end GI.RAM.First.Quartic.Inflation.Affine.Data

