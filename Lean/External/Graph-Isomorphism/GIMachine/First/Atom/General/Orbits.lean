module

public import GIMachine.First.Atom.General.Orbits.Test

@[expose] public section

/-!
# Ordered denominator orbits for the general atom routine

The visible data consist of the degree and the permutations for the
kernel generators. Each output label is the exact quotient position
used by the recursive domain. Arbitrary orbit sizes are allowed.
-/

noncomputable section

namespace GI.RAM.First.Atom.General.Orbits

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View)
    {T : α → Type} [∀ a, Group (T a)]
    (φ : ∀ a, (v a).G →* T a) (t : ∀ a, List (v a).G)
    (ht : ∀ a, listGroup (t a) = (φ a).ker)
    (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (t a).map (v a).act))

include hn hg

theorem later (i j : ∀ a, Fin (v a).n) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit (Later (label (v a) (φ a) (t a) (ht a)) (i a)
      (label (v a) (φ a) (t a) (ht a) (j a)))) := by
  let n := fun a => (v a).n
  have hk := Num.finIndex Γ n
  have hm : Num (Γ.bindFin n) (fun z => bit (i z.1 < z.2)) := by
    apply ((hi.liftFin n).iteLt hk (Num.const _ 1) (Num.const _ 0)).congr
    intro z
    split
    · exact (bit_true (show i _ < _ from ‹_›)).symm
    · exact (bit_false (show ¬ i _ < _ from ‹_›)).symm
  have he := equal (fun z : Σ a, Fin (n a) => v z.1) (T := fun z => T z.1)
    (fun z => φ z.1) (fun z => t z.1) (fun z => ht z.1) (hn.liftFin n) (hg.liftFin n)
    Sigma.snd (fun z => j z.1) hk (hj.liftFin n)
  exact witness hn (fun a k => i a < k ∧ label (v a) (φ a) (t a) (ht a) k =
    label (v a) (φ a) (t a) (ht a) (j a)) (bit_and hm he)

theorem retained :
    Num (Γ.bindFin fun a => (v a).n) (fun z =>
      bit (¬Later (label (v z.1) (φ z.1) (t z.1) (ht z.1)) z.2
        (label (v z.1) (φ z.1) (t z.1) (ht z.1) z.2))) := by
  let n := fun a => (v a).n
  have hk := Num.finIndex Γ n
  exact bit_not (later (fun z : Σ a, Fin (n a) => v z.1) (T := fun z => T z.1)
    (fun z => φ z.1) (fun z => t z.1) (fun z => ht z.1) (hn.liftFin n) (hg.liftFin n)
    Sigma.snd Sigma.snd hk hk)

theorem classes :
    Num Γ (fun a => Fintype.card (Quotient ((v a).D.orbits (φ a) (t a) (ht a)).r)) := by
  let f := fun a => label (v a) (φ a) (t a) (ht a)
  apply (Num.sumFin hn (f := fun a i => bit (¬Later (f a) i (f a i)))
    (retained v φ t ht hn hg)).congr
  intro a
  rw [count,show f a = _ from rfl,class_list]
  let P := (v a).D.orbits (φ a) (t a) (ht a)
  exact View.list_size P.points (List.nodup_dedup _) P.covers

theorem index (j : ∀ a, Fin (v a).n) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => ((v a).D.orbits (φ a) (t a) (ht a)).points.idxOf
      (Quotient.mk _ ((v a).e.symm (j a)))) := by
  let f := fun a => label (v a) (φ a) (t a) (ht a)
  let n := fun a => (v a).n
  have h := later (fun z : Σ a, Fin (n a) => v z.1) (T := fun z => T z.1)
    (fun z => φ z.1) (fun z => t z.1) (fun z => ht z.1) (hn.liftFin n) (hg.liftFin n)
    Sigma.snd (fun z => j z.1) (Num.finIndex Γ n) (hj.liftFin n)
  apply (Num.sumFin hn (f := fun a i => bit (¬Later (f a) i (f a i) ∧ Later (f a) i (f a (j a))))
    (bit_and (retained v φ t ht hn hg) h)).congr
  intro a
  rw [rank _ _ (List.mem_ofFn.mpr ⟨j a,rfl⟩),show f a = _ from rfl,class_list]
  rfl

theorem compute :
    Num Γ (fun a => Fintype.card (Quotient ((v a).D.orbits (φ a) (t a) (ht a)).r)) ∧
    Word Γ (fun a => fields ((v a).D.points.map fun y =>
      ((v a).D.orbits (φ a) (t a) (ht a)).points.idxOf (Quotient.mk _ y))) := by
  refine ⟨classes v φ t ht hn hg,?_⟩
  let n := fun a => (v a).n
  let P := fun a => (v a).D.orbits (φ a) (t a) (ht a)
  let f := fun a i => (P a).points.idxOf (Quotient.mk _ ((v a).e.symm i))
  have hi := index (fun z : Σ a, Fin (n a) => v z.1) (T := fun z => T z.1)
    (fun z => φ z.1) (fun z => t z.1) (fun z => ht z.1) (hn.liftFin n) (hg.liftFin n)
    Sigma.snd (Num.finIndex Γ n)
  apply (Word.tabulateFin hn (f := fun a i => Codec.nat.put (f a i)) hi.put).congr
  intro a
  rw [List.ofFn_eq_map,← (v a).order,List.map_map,fields,List.flatMap_def,List.map_map]
  simp only [Function.comp_def,f,P,Equiv.symm_apply_apply]

end GI.RAM.First.Atom.General.Orbits
