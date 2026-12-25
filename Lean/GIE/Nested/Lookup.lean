module

public import GIE.Nested.Read

@[expose] public section

/-! # Computing the induced action and pulling the target back -/

noncomputable section
namespace GIE.Nested

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u c : ℕ}

variable {α : Type} {Γ : Context α} {u c : α → ℕ} {A : ∀ i, Support (u i)}
  {g : ∀ i, Perm (Fin (u i))} {r : ∀ i, Perm (Fin (c i))}

theorem induced_table {H : α → Type} [∀ i, Group (H i)]
    (ρ : ∀ i, H i →* Perm (Fin (u i)))
    (h : ∀ i a, move (A i).family (ρ i a) = (A i).family)
    (a : ∀ i, H i) (hu : Num Γ u) (ha : Listed Γ A) (w : Scan.Table Γ (fun i => ρ i (a i))) :
    Scan.Table Γ (fun i => induced (A i) (ρ i) (h i) (a i)) := by
  let n i := (A i).names.length
  apply Scan.table ha.count
  apply identify (Γ := Γ.bindFin n) (u := fun z => u z.1) (A := fun z => A z.1) (j := fun z => induced (A z.1) (ρ z.1) (h z.1) (a z.1) z.2)
    (ha.liftFin n)
  have x := push_word (hu.liftFin n) (w.liftFin n) (read_entries ha)
  exact Word.congr x fun z => congrArg roster (at_name (A z.1) (ρ z.1) (h z.1) (a z.1) z.2).symm

theorem mask_word {l : ∀ i, List (Name (u i))}
    (hu : Num Γ u) (ha : Listed Γ A) (hg : Scan.Table Γ g) (hl : Written Γ l) :
    SetWord Γ (fun i => mask (A i) (move (l i).toFinset (g i)⁻¹)) := by
  let n i := (A i).names.length
  have p := push_word (hu.liftFin n) ((hg.inv hu).liftFin n) (read_entries ha)
  apply SetWord.make ha.count
  apply (contains (hl.liftFin n) p).congr
  intro z
  apply congrArg bit
  simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and]
  have e := moves (l z.1).toFinset (g z.1)⁻¹ (push (g z.1)⁻¹ ((A z.1).names.get z.2))
  apply propext
  change push ((g z.1)⁻¹)⁻¹ (push (g z.1)⁻¹ ((A z.1).names.get z.2)) ∈ _ ↔ _ at e
  rwa [inv_inv,push_cancel,iff_comm] at e

theorem encode_word {X : ∀ i, Data (c i) (u i)}
    (hu : Num Γ u) (hc : Num Γ c) (ha : Listed Γ A) (hg : Scan.Table Γ g)
    (hr : Scan.Table Γ r) (hx : Given Γ X) :
    Records.Given Γ (fun i =>
      (content (X i)).map (Weighted.map (encode (A i) (r i) (g i)))) := by
  let n i := (X i).length
  have v := entries hx
  have a := push_word (hc.liftFin n) (hr.liftFin n) v.name
  have b := mask_word (Γ := Γ.bindFin n) (u := fun z => u z.1) (A := fun z => A z.1) (hu.liftFin n) (ha.liftFin n) (hg.liftFin n) v.inside
  have k := blocks_word (hc.liftFin n) (ha.count.liftFin n) a b
  have q := hx.map (B := fun i => Row (c i + (A i).names.length))
    (g := fun _ => word roster) (fun i => Weighted.map (encode (A i) (r i) (g i) ∘ key))
    (writePair k (writePair v.tag v.weight))
  apply Word.congr q
  intro i
  exact congrArg (records (word roster))
    (Weighted.map_map (X i) key (encode (A i) (r i) (g i))).symm

end GIE.Nested
