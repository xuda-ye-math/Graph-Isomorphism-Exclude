module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Lift
public import GIMachine.First.Direct.Row

@[expose] public section

/-!
# Returning along the projected action

Sift on the faithful first permutation to recover the unique second
permutation. Applying this to the list in order and then to the
representative implements the actual quotient-map answer.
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

open GI.RAM.First.Factor

variable (v : Seen Γ D)
include v

theorem Seen.project (g : ∀ i, J i)
    (hg : Scan.Table Γ (fun i => (D i).base.action (g i))) :
    Scan.Table Γ (fun i => (D i).target ((D i).project (g i))) := by
  let l := fun i => (D i).base.gens.map (Factor.visible (D i))
  let p := fun i => ((D i).base.action (g i),(1 : Faithful.Perm (b i)))
  have seed : Scan.Record Γ p := ⟨hg,Scan.Table.identity v.degree⟩
  have z := Atom.Recover.recover (fun i => view (s i) (b i)) l
    (fun i => rest (s i) (b i)) (fun i => initial (s i) (b i)) p (v.size.add v.degree)
    (pack_list v.size v.degree v.cols) (rest_word b v.size)
    (initial_word v.size v.degree) (pack v.size v.degree seed)
  have q := unpack (p := fun i => Sift.recover (Factor.action (s i) (b i)) (rest (s i) (b i))
    (initial (s i) (b i)) (l i) (p i)) v.size v.degree z
  apply Word.congr q.right
  intro i
  exact congrArg (Codec.permutation _).put
    (congrArg Prod.snd (First.Direct.recoverPair (D i).base
      ((D i).target.comp (D i).project) (g i)))

theorem Seen.projectList (l : ∀ i, List (J i))
    (hl : PermList Γ (fun i => (l i).map (D i).base.action)) :
    PermList Γ (fun i => ((l i).map (D i).project).map (D i).target) := by
  let n := fun i => (l i).length
  let a := fun i => ⇑(D i).base.action
  have len := Atom.Probe.count (l := l) (f := a) hl
  have elt := Atom.Probe.entries (l := l) (f := a) hl v.size
  have view := v.weaken (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have seen := view.project (fun z => (l z.1).get z.2) elt
  apply Word.congr (Atom.Probe.mapTables (l := l)
    (fun i g => (D i).target ((D i).project g)) len seen)
  intro i
  dsimp only
  rw [List.map_map]
  rfl

theorem Seen.projectCoset (z : ∀ i, GeneratorCoset (J i))
    (hz : Word Γ (fun i => Pullback.coset (D i).base.action (z i))) :
    Word Γ (fun i => Pullback.coset (D i).target ((z i).project (D i).project)) := by
  obtain ⟨l,g⟩ := Pullback.parts (fun i => (D i).base.action) z v.size hz
  exact Word.append (v.projectList _ l) (v.project _ g)

theorem Seen.descend (a : ∀ i, Answer (J i))
    (ha : Word Γ (fun i => Pullback.reply (D i).base.action (a i))) :
    Word Γ (fun i => Pullback.reply (D i).target ((D i).descend (a i))) := by
  let z := fun i => (a i).getD ⟨[],1⟩
  have read := v.projectCoset z (Pullback.content (fun i => (D i).base.action) a v.size ha)
  apply (ha.iteTop ((Word.bit Γ true).append read) (Word.bit Γ false)).congr
  intro i
  dsimp only [z]
  cases a i <;> rfl

end Preimage
end GI.Quartic.TableRAM.Primitive

