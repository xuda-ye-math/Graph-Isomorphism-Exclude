module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Factor
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Intersection
public import GIMachine.First.Direct.Extension.Columns

@[expose] public section

/-!
# Lifting table entries through a numbered quotient map

Sifting recovers the prescribed representative and list lifts. The
kernel list is appended before compression, exactly as in the
definition of the lifted cell. An absent cell remains absent.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Preimage

variable {α : Type} {Γ : Context α} {d s b : α → ℕ}
    {J H : α → Type} [∀ i, Group (J i)] [∀ i, Group (H i)]
    {D : ∀ i, Fixed.Projection (d i) (s i) (b i) (J i) (H i)}

structure Seen (Γ : Context α) (D : ∀ i, Fixed.Projection (d i) (s i) (b i) (J i) (H i)) :
    Prop where
  size : Num Γ s
  degree : Num Γ b
  cols : Scan.Batch Γ (fun i => (D i).base.gens.map (Factor.visible (D i)))

variable (v : Seen Γ D)

include v

theorem Seen.rep (g : ∀ i, H i) (hg : Scan.Table Γ (fun i => (D i).target (g i))) :
    Scan.Table Γ (fun i => (D i).base.action ((D i).lift (g i))) := by
  let xs := fun i => (D i).base.gens.map (Factor.visible (D i))
  have lift := Factor.lift_word v.size v.degree (Factor.pack_list v.size v.degree v.cols) hg
  have t := Factor.unpack (p := fun i => Factor.lift (xs i) ((D i).target (g i)))
    v.size v.degree lift
  apply Word.congr t.left
  exact fun i => congrArg (Codec.permutation _).put
    (congrArg Prod.fst (Factor.lift_eq (D i) (g i))).symm

theorem Seen.generators (l : ∀ i, List (H i))
    (hl : PermList Γ (fun i => (l i).map (D i).target)) :
    PermList Γ (fun i => ((D i).generators (l i)).map (D i).base.action) := by
  have data := Factor.generators_word v.size v.degree v.cols hl
  apply Word.congr (First.Direct.Extension.left v.size v.degree data)
  intro i
  apply congrArg (Codec.permutation _).list.put
  dsimp only
  rw [← Factor.generators_eq,List.map_map]
  rfl

theorem Seen.coset (z : ∀ i, GeneratorCoset (H i))
    (hz : Word Γ (fun i => Pullback.coset (D i).target (z i))) :
    Word Γ (fun i => Pullback.coset (D i).base.action
      ⟨(D i).generators (z i).generators,(D i).lift (z i).rep⟩) := by
  obtain ⟨l,g⟩ := Pullback.parts (fun i => (D i).target) z v.degree hz
  exact Word.append (v.generators _ l) (v.rep _ g)

theorem Seen.pull (a : ∀ i, Answer (H i))
    (ha : Word Γ (fun i => Pullback.reply (D i).target (a i))) :
    Word Γ (fun i => Pullback.reply (D i).base.action ((D i).pull (a i))) := by
  let z := fun i => (a i).getD ⟨[],1⟩
  have read := v.coset z (Pullback.content (fun i => (D i).target) a v.degree ha)
  apply (ha.iteTop ((Word.bit Γ true).append read) (Word.bit Γ false)).congr
  intro i
  dsimp only [z]
  cases a i <;> rfl

theorem Seen.weaken {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Seen Δ (fun i => D (e i)) :=
  ⟨v.size.pull e inc.port inc.value,v.degree.pull e inc.port inc.value,v.cols.weaken inc⟩

end Preimage
end GI.Quartic.TableRAM.Primitive

