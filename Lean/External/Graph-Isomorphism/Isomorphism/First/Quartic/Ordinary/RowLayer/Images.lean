module

public import Isomorphism.First.Quartic.Ordinary.RowLayer.Numbering
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Address
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Descending permutations through a surjective parent table

For each input row, test each candidate target by searching for one
position of the input row mapping there. Surjectivity supplies such a
position and equivariance guarantees agreement on the entire fiber.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Orbits.Known

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)
open GI.RAM.First.Atom.General.Orbits (witness)

variable {α : Type} {Γ : Formula.Context α} {z : α → System} (h : Known Γ z)
    (p : ∀ i, Perm (z i).n) (q : ∀ i, Perm (z i).L.count)
    (hp : Scan.Table Γ p)
    (eqv : ∀ i k, (z i).L.layer.parent (p i k) = q i ((z i).L.layer.parent k))

include h hp eqv

theorem targets (a b : ∀ i, Fin (z i).L.count)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Num Γ (fun i => bit (b i = q i (a i))) := by
  let n := fun i => (z i).n
  let f := fun i => (z i).L.layer.parent
  have hi := Num.finIndex Γ n
  have hl := h.liftFin n
  have hs := hl.parent Sigma.snd hi
  have ht := hl.parent (fun k => p k.1 k.2) ((hp.liftFin n).apply (j := Sigma.snd) hi)
  have he := bit_and (bit_eq_num hs (ha.liftFin n)) (bit_eq_num ht (hb.liftFin n))
  apply (witness h.positions (fun i k =>
    (f i k).val = (a i).val ∧ (f i (p i k)).val = (b i).val) he).congr
  intro i
  apply congrArg bit
  apply propext
  simp only [Fin.val_inj]
  constructor
  · rintro ⟨k,hk,hb'⟩
    exact hb'.symm.trans ((eqv i k).trans (congrArg (q i) hk))
  · intro he'
    obtain ⟨k,hk⟩ := (z i).L.layer.covers (a i)
    exact ⟨k,hk,(eqv i k).trans ((congrArg (q i) hk).trans he'.symm)⟩

theorem target (a : ∀ i, Fin (z i).L.count) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => (q i (a i)).val) := by
  let n := fun i => (z i).L.count
  exact RowMarks.locate h.classes _ ((h.liftFin n).targets (fun k => p k.1)
    (fun k => q k.1) (hp.liftFin n) (fun k => eqv k.1) (fun k => a k.1) Sigma.snd
    (ha.liftFin n) (Num.finIndex Γ n))

theorem descend : Scan.Table Γ q := by
  let n := fun i => (z i).L.count
  exact Scan.table h.classes ((h.liftFin n).target (fun k => p k.1)
    (fun k => q k.1) (hp.liftFin n) (fun k => eqv k.1) Sigma.snd (Num.finIndex Γ n))

end GI.Quartic.OrdinaryRAM.Regular.Rows.Orbits.Known

