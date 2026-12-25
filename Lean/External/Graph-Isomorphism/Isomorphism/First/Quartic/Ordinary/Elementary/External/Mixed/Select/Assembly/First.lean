module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.Fixer

@[expose] public section

/-!
# First successful candidate with an identity fallback

The scan preserves the order of the given list even when different
elements have the same image under the recorded homomorphism.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

variable {α : Type} {Γ : Formula.Context α} {H : α → Type} [∀ i, Group (H i)]
    {n : α → ℕ} (u : ∀ i, H i →* Perm (n i)) (l : ∀ i, List (H i))
    (p : ∀ i, H i → Bool)
    (hn : Num Γ n) (hl : PermList Γ (fun i => (l i).map (u i)))
    (hp : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (p z.1 ((l z.1).get z.2) = true)))

include hn hl hp in
theorem filter :
    PermList Γ (fun i => ((l i).filter (p i)).map (u i)) := by
  have ht := Atom.Probe.entries (l := l) (f := fun i => u i) hl hn
  have hq := Atom.Probe.singleIf (p := fun z => p z.1 ((l z.1).get z.2) = true) ht hp
  apply Word.congr (Atom.Probe.collect (l := l)
    (fun i g => if p i g then [u i g] else [])
    (Atom.Probe.count (l := l) (f := fun i => u i) hl) hq)
  intro i
  simp only [Atom.Probe.filter_eq]

include hn hl hp in
theorem findOne :
    Scan.Table Γ (fun i => u i (((l i).find? (p i)).getD 1)) := by
  let ls := fun i => ((l i).filter (p i)).map (u i) ++ [1]
  have hs : PermList Γ ls := (filter u l p hn hl hp).append
    ((PermList.empty n).cons (Scan.Table.identity hn))
  let j := fun i => (⟨0,by simp [ls]⟩ : Fin (ls i).length)
  apply Word.congr (hs.get hn (i := j) (Num.const Γ 0))
  intro i
  change (Codec.permutation _).put ((ls i).get (j i)) = _
  have he : (ls i).head? = some (u i (((l i).find? (p i)).getD 1)) := by
    simp only [ls,List.head?_append,List.head?_map,List.head?_filter,List.head?_cons]
    cases (l i).find? (p i) <;> simp
  have hh : (ls i).head? = some ((ls i).get (j i)) := by
    rw [List.head?_eq_getElem?]
    exact List.getElem?_eq_getElem (j i).isLt
  exact congrArg (Codec.permutation _).put (Option.some.inj (hh.symm.trans he))

theorem table_mul (g h : ∀ i, H i) (hn : Num Γ n)
    (hg : Scan.Table Γ (fun i => u i (g i))) (hh : Scan.Table Γ (fun i => u i (h i))) :
    Scan.Table Γ (fun i => u i (g i * h i)) :=
  Word.congr (hg.mul hh hn) (fun i => by simp only [map_mul])

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

