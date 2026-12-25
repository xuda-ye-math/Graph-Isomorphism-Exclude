module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Bounded.Alphabet

@[expose] public section

/-!
# The two greedy scans as bounded list iterations

An extension by a conjugacy class uses the visible order of the entire
group. No test of simplicity or search over subgroup presentations is
part of the program.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Bounded

open GI.RAM.QuarticProjection.Listed

variable {α β : Type} {Γ : Formula.Context α} {a : α → Alphabet}

namespace Listed
variable (h : Listed Γ a)
include h

theorem grow (normal : Bool) (x : ∀ i, (a i).H)
    (hx : Scan.Table Γ (fun i => (a i).u (x i))) :
    PermList Γ (fun i => ((a i).grow normal (x i)).map (a i).u) := by
  cases normal
  · exact (PermList.empty (fun i => (a i).n)).cons hx
  · let k := fun i => ((a i).xs.map (a i).u).length
    have hg := h.source.entries h.degree
    have hn := h.degree.liftFin k
    have ht := h.source.map (f := fun i g => g * (a i).u (x i) * g⁻¹)
      ((hg.mul (hx.liftFin k) hn).mul (hg.inv hn) hn)
    apply Word.congr ht
    intro i
    simp [Alphabet.grow,Selection.Scan.conjugates,List.map_map,Function.comp_def]

theorem check (normal : Bool) (l : ∀ i, List (a i).H)
    (hl : PermList Γ (fun i => (l i).map (a i).u)) :
    Num Γ (fun i => bit ((a i).check normal (l i))) := by
  have ht := Atom.Probe.count (l := fun i => Selection.elements (l i))
    (f := fun i => (a i).u) (h.elements l hl)
  cases normal
  · exact power h.prime ht (fun i => (a i).prime.one_lt)
  · apply (bit_not (Anchor.equal ht h.size)).congr
    intro i
    simp [Alphabet.check,Selection.proper,Alphabet.size]

theorem step (normal : Bool) (j : ∀ i, Fin (a i).xs.length)
    (hj : Num Γ (fun i => (j i).val))
    (hl : PermList Γ (fun i => ((a i).state normal (j i).val).map (a i).u)) :
    PermList Γ (fun i => ((a i).state normal ((j i).val+1)).map (a i).u) := by
  have hx := Atom.Probe.get (l := fun i => (a i).xs) (f := fun i => (a i).u)
    h.source h.degree (i := j) hj
  have ht : PermList Γ (fun i => ((a i).trial normal (j i)).map (a i).u) := by
    apply Word.congr ((h.grow normal (fun i => (a i).xs.get (j i)) hx).append hl)
    intro i
    simp only [Alphabet.trial,List.map_append]
  apply Word.congr (Atom.Grow.test (p := fun i => (a i).check normal ((a i).trial normal (j i)))
    ht hl (h.check normal (fun i => (a i).trial normal (j i)) ht))
  intro i
  simp only [Alphabet.step (a i) normal (j i),apply_ite (List.map (a i).u)]

theorem run (normal : Bool) :
    PermList Γ (fun i => ((a i).state normal (a i).xs.length).map (a i).u) := by
  let n := fun i => (a i).xs.length
  let w := fun i j => (Codec.permutation (a i).n).list.put
    (((a i).state normal j).map (a i).u)
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have H : Listed Δ (fun z => a z.1) :=
    h.pull Sigma.fst (fun i => some (some i)) (fun _ _ => rfl)
  have hj : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
  have old : PermList Δ (fun z => ((a z.1).state normal z.2.val).map (a z.1).u) :=
    Word.input Δ none
  refine Word.iterateFin (v := w) (PermList.empty (fun i => (a i).n)) h.count
    (H.step normal Sigma.snd hj old)
    (Atom.Probe.space_num h.degree (h.count.mul (h.count.add (Num.const _ 1)))) ?_
  intro i j _
  apply Atom.Probe.list_size
  rw [List.length_map]
  exact (a i).bound _ _

theorem seek : PermList Γ (fun i => (Selection.Scan.seek (a i).xs).map (a i).u) :=
  Word.congr (h.run true) (fun i => by simp only [Alphabet.normal])

theorem pgens :
    PermList Γ (fun i => (Selection.Scan.pgens (a i).p (a i).xs).map (a i).u) :=
  Word.congr (h.run false) (fun i => by simp only [Alphabet.sylow])

end Listed
end Bounded
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

