module

public import Isomorphism.LogSquared.MatchRAM.Accept

@[expose] public section

/-! # Searching the ordered family list at one field parameter -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a : α → Deck} {j : ∀ i, Trial (a i).rows.length}
variable (w : Ready Γ a) (g : Given Γ (fun i => (j i).val))

def families (d : Deck) (z : Trial d.rows.length) : List (Family z) :=
  tags (Format.ofTrial z).table z.val

def selected (d : Deck) (z : Trial d.rows.length) : Option (Family z) :=
  (families d z).find? (checkTag d z)

theorem selected_eq (d : Deck) (z : Trial d.rows.length) :
    selected d z = Models.tryField d.rows z := rfl

theorem given_lift (n : α → ℕ) (h : Given Γ (fun i => (j i).val)) :
    Given (Γ.bindFin n) (fun z => (j z.1).val) :=
  ⟨h.dim.liftFin n,h.prime.liftFin n,h.exponent.liftFin n⟩

include w g

theorem family_list :
    Archive.Visible Γ (fun i => (Format.ofTrial (j i)).marker)
      (fun i => families (a i) (j i)) :=
  markers (b := fun i => (j i).val) (space w.rows.count j g) g

theorem family_test :
    Num (Γ.bindFin fun i => (families (a i) (j i)).length)
      (fun z => bit (checkTag (a z.1) (j z.1) ((families (a z.1) (j z.1)).get z.2) = true)) := by
  let n := fun i => (families (a i) (j i)).length
  exact accepts (Γ := Γ.bindFin n) (a := fun z => a z.1) (j := fun z => j z.1) (w.lift n) (given_lift (j := j) n g)
    (fun z => (families (a z.1) (j z.1)).get z.2) (family_list (j := j) w g).entries

theorem no_family : Num Γ (fun i => bit (selected (a i) (j i) = none)) :=
  find_none (l := fun i => families (a i) (j i)) (q := fun i => checkTag (a i) (j i))
    (family_list (j := j) w g).count (family_test (j := j) w g)

theorem selected_tag {t : ∀ i, Family (j i)}
    (e : ∀ i, selected (a i) (j i) = some (t i)) :
    Word Γ (fun i => (Format.ofTrial (j i)).marker (t i)) := by
  obtain ⟨k,hk,h⟩ := find_some (l := fun i => families (a i) (j i))
    (q := fun i => checkTag (a i) (j i)) (family_list (j := j) w g).count
    (family_test (j := j) w g) e
  exact ((family_list (j := j) w g).get k hk).congr
    fun i => congrArg (Format.ofTrial (j i)).marker (h i)

end GI.LogSquared.Wide.Wire.MatchPlay
end
