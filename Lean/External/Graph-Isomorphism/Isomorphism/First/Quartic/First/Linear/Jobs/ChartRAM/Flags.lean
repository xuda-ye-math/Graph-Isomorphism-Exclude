module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Masks
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Pairs
public import GIMachine.Quartic.Binary.Basic

@[expose] public section

/-!
# Duplicating row decisions and masking the left column

Use all root permutations in the given order. A row contributes a
constant block of decision bits, including an empty block if the
kernel generator list was empty.
-/

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image

variable {α : Type} {Γ : Context α}

theorem copy_flags {I : α → Type} (l : ∀ a, List (I a)) (b : ∀ a, I a → Bool)
    {k : α → ℕ} (hk : Num Γ k) (hb : Word Γ (fun a => (l a).map (b a))) :
    Word Γ (fun a => flags (l a) (k a) (b a)) := by
  let n := fun a => (l a).length
  have hl : Num Γ n := hb.length.congr (fun _ => List.length_map _)
  apply Restrict.flatMap_word (l := l) (f := fun a i => List.replicate (k a) (b a i)) hl
  have h := (hb.liftFin n).drop (Num.finIndex Γ n)
  apply (h.iteTop (hk.liftFin n).ones (GI.RAM.Quartic.Binary.zeros (hk.liftFin n))).congr
  intro z
  rw [List.drop_eq_getElem_cons (by rw [List.length_map]; exact z.2.isLt),List.getElem_map]
  change (if b z.1 ((l z.1).get z.2) then _ else _) = _
  cases b z.1 ((l z.1).get z.2) <;> rfl

theorem masked_left {H : α → Type} [∀ a, Group (H a)] {n : α → ℕ}
    (f : ∀ a, H a →* GI.Faithful.Perm (n a)) (r : ∀ a, List (H a)) (u : α → Bits)
    (hlen : ∀ a, (u a).length = (r a).length)
    (hn : Num Γ n) (hr : PermList Γ (fun a => (r a).map (f a))) (hu : Word Γ u) :
    PermList Γ (fun a => (masked (u a) (r a)).map fun g => f a g.1) := by
  let l := fun a => masked (u a) (r a)
  let m := fun a => (l a).length
  have right : PermList Γ (fun a => (l a).map fun g => f a g.2) := by
    apply Word.congr hr
    intro a
    exact congrArg (Codec.permutation _).list.put (by
      dsimp only
      rw [← masked_right (u a) (r a) (hlen a),List.map_map]; rfl)
  have hm : Num Γ m := Atom.Probe.count (l := l) (f := fun a g => f a g.2) right
  apply Atom.Probe.mapTables (l := l) (fun a g => f a g.1) hm
  have ht := Atom.Probe.entries (l := l) (f := fun a g => f a g.2) right hn
  have h := (hu.liftFin m).drop (Num.finIndex Γ m)
  apply (h.iteTop ht (Scan.Table.identity (hn.liftFin m))).congr
  intro z
  have hz : z.2.val < (u z.1).length := by
    have hh := z.2.isLt
    simp only [m,l,masked,List.length_zipWith] at hh
    exact lt_of_lt_of_le hh (min_le_left _ _)
  simp only [List.drop_eq_getElem_cons hz,List.headD_cons,List.get_eq_getElem,l,masked,
    List.getElem_zipWith]
  split <;> simp only [map_one]

end GI.Quartic.Large.Linear.Jobs.ChartRAM

