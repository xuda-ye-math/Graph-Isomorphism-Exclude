module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Domain
public import Isomorphism.SingleExponential.Auxiliary.Operators.Pair

@[expose] public section

/-!
# Computing a label row entry

Run one simultaneous orbit search on the label and the ordered universal
domain. The generator tables are paired in the original list order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.PaintRAM

open Formula First First.Image GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators.PaintOrder Equiv

variable {α : Type} {Γ : Context α} {X G : α → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Group (G i)]
    (d : ∀ i, Tables.Subset.Domain (X i)) (π : ∀ i, G i →* Perm (X i))
    (l : ∀ i, List (G i)) (hs : Num Γ (fun i => Fintype.card (X i)))
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hg : PermList Γ (fun i => (l i).map ((table (d i)).comp (π i))))

include hs hb hg

theorem images : PermList Γ (fun i => (l i).map ((action (d i)).comp (π i))) := by
  let n := fun i => (l i).length
  let f := fun i => (table (d i)).comp (π i)
  apply Atom.Probe.mapTables (l := l) _ (Atom.Probe.count (l := l) (f := fun i => f i) hg)
  exact move (Γ := Γ.bindFin n) (X := fun z => X z.1) (fun z => d z.1)
    (hs.liftFin n) (hb.liftFin n) (fun z => π z.1 ((l z.1).get z.2))
    (Atom.Probe.entries (l := l) (f := fun i => f i) hg hs)

theorem row {n : α → ℕ} (hl : ∀ i, listGroup (l i) = ⊤)
    (ρ : ∀ i, G i →* Perm (Fin (n i))) (hn : Num Γ n)
    (hr : PermList Γ (fun i => (l i).map (ρ i)))
    (x₀ x : ∀ i, Fin (n i)) (u v : ∀ i, Coloring.Domain (X i))
    (h₀ : Num Γ (fun i => (x₀ i).val)) (hx : Num Γ (fun i => (x i).val))
    (hu : Num Γ (fun i => (number (d i) (u i)).val))
    (hv : Num Γ (fun i => (number (d i) (v i)).val)) :
    Num Γ (fun i => bit (Representation.Label.rowFrom (ρ i) (π i) (x₀ i) (x i) (u i) (v i))) := by
  let f := fun i => (action (d i)).comp (π i)
  apply (PairOrbit.test ρ f hn (count d hs hb) x₀ (fun i => number (d i) (u i))
    h₀ hu l hr (images d π l hs hb hg) hl x (fun i => number (d i) (v i)) hx hv).congr
  intro i
  apply congrArg bit
  apply propext
  apply exists_congr
  intro r
  change _ ∧ (number (d i)).permCongr (Coloring.move _ (π i r))
    (number (d i) (u i)) = number (d i) (v i) ↔ _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]

end GI.RAM.Auxiliary.SingleExponential.PaintRAM
