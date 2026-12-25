module

public import GIMachine.Quartic.Affine.Digit.Choice
public import GIMachine.Quartic.Solvable.Multiplicative.Arithmetic
public import GIMachine.Quartic.Solvable.Selection.Pick
public import GIMachine.First.Atom.Prime.Power

@[expose] public section

/-!
# Finding the digit subgroup in the numbered cover

Compute the powers directly on permutation tables. A single scan
of the integers through the composition bound returns the first
successful list, with the original list as the default.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Vector.Affine.Digit GI.Service GI.Faithful

variable {α : Type} {Γ : Context α} {m l d : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)] (u : ∀ a, G a →* Perm (m a))
    (s b : ∀ a, List (G a))

theorem powers (hm : Num Γ m) (hl : Num Γ l)
    (hs : PermList Γ (fun a => (s a).map (u a)))
    (hb : PermList Γ (fun a => (b a).map (u a))) :
    PermList Γ (fun a => (GI.Vector.Affine.Digit.generators (s a) (b a) (l a)).map (u a)) := by
  have t := Atom.Probe.entries (l := s) (f := fun a => u a) hs hm
  have v := Atom.Probe.mapTables (l := s) (fun a g => u a g ^ l a)
    (Atom.Probe.count (l := s) (f := fun a => u a) hs)
    (t.power (hm.liftFin _) (hl.liftFin _))
  apply Word.congr (v.append hb)
  intro a
  simp only [GI.Vector.Affine.Digit.generators, List.map_append, List.map_map, Function.comp_def, map_pow]

theorem success (hu : ∀ a, Function.Injective (u a))
    (hg : ∀ a, listGroup (s a) = ⊤) (hm : Num Γ m) (hl : Num Γ l)
    (hs : PermList Γ (fun a => (s a).map (u a)))
    (hb : PermList Γ (fun a => (b a).map (u a))) :
    Num Γ (fun a => bit (succeeds (s a) (b a) (l a) = true)) := by
  have h := hs.included (powers u s b hm hl hs hb) hm
  apply (bit_and (Solvable.Multiplicative.prime_bit hl) (bit_not h)).congr
  intro a
  simp only [listGroup_map, Subgroup.map_le_map_iff_of_injective (hu a), hg,
    top_le_iff, succeeds_iff, ne_eq]

variable {P A : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    [∀ a, Group (A a)] (D : ∀ a, Domain (G a) (P a))
    (f : ∀ a, G a →* A a) [∀ a, IsCyclic (f a).range]

set_option maxHeartbeats 600000 in
theorem choose_word (hu : ∀ a, Function.Injective (u a))
    (hg : ∀ a, listGroup (s a) = ⊤) (hk : ∀ a, listGroup (b a) = (f a).ker)
    (hh : ∀ a, GammaHat (d a) (f a).range) (hm : Num Γ m) (hd : Num Γ d)
    (hs : PermList Γ (fun a => (s a).map (u a)))
    (hb : PermList Γ (fun a => (b a).map (u a))) :
    PermList Γ (fun a => (choose (D a) (f a) (s a) (b a) (hg a) (hk a) (hh a)).gens.map (u a)) := by
  let xs := fun a => List.range (d a+1)
  let k := fun a => (xs a).length
  let pack := fun a (w : List (G a)) => (Codec.permutation (m a)).list.put (w.map (u a))
  have hx : Num Γ k := (hd.add (Num.const _ 1)).congr fun _ => List.length_range.symm
  have hl : Num (Γ.bindFin k) (fun z => (xs z.1).get z.2) :=
    (Num.finIndex Γ k).congr fun z => by simp [xs]
  have test := success (fun z => u z.1) (fun z => s z.1) (fun z => b z.1)
    (fun z => hu z.1) (fun z => hg z.1) (hm.liftFin k) hl (hs.liftFin k) (hb.liftFin k)
  have data := powers (fun z => u z.1) (fun z => s z.1) (fun z => b z.1)
    (hm.liftFin k) hl (hs.liftFin k) (hb.liftFin k)
  apply Word.congr (Solvable.Selection.pick xs (fun a => succeeds (s a) (b a))
    (fun a n => pack a (GI.Vector.Affine.Digit.generators (s a) (b a) n)) hx test data hs)
  intro a
  exact (choice_eq (f a) (s a) (b a) (D a) (hg a) (hk a) (hh a) (pack a)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Digit
