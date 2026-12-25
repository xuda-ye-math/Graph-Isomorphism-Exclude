module

public import Isomorphism.First.Quartic.Projection.Tests
public import GIMachine.First.Affine.Chart.Letters.Last
public import GITheory.Bound.Intersection.Enumeration

@[expose] public section

/-!
# Enumerating a subgroup of a bounded cover

All products are formed in the numbered action. Removing all but the
last occurrence gives the same ordering as the abstract enumeration.
The intermediate list bound uses the order of the source group, even
when the symmetric group of the numbered action is much larger.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First First.Image First.Affine.Chart.Letters

variable {α : Type} {Γ : Context α} {n B : α → ℕ} {xs gs : ∀ a, List (Perm (n a))}

theorem fresh (hn : Num Γ n) (h : PermList Γ xs) {i : ∀ a, Fin (xs a).length}
    (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => bit (Last.fresh id (xs a) (i a))) := by
  let m := fun a => (xs a).length
  have he := equal (hn.liftFin m) ((h.get hn hi).liftFin m) (h.entries hn)
  have hm := (hi.liftFin m).iteLt (Num.finIndex Γ m) he (Num.const _ 0)
  apply (noneFin h.count (p := fun a j => i a < j ∧ (xs a).get (i a) = (xs a).get j) ?_).congr
  · intro a
    simp only [Last.fresh, id_eq, not_and, ne_eq]
  apply hm.congr
  intro z
  split
  · rw [and_iff_right (show i z.1 < z.2 from ‹_›)]
  · exact (bit_false (fun h => ‹¬_› h.1)).symm

theorem dedup (hn : Num Γ n) (h : PermList Γ xs) :
    PermList Γ (fun a => (xs a).dedup) := by
  let m := fun a => (xs a).length
  have hf := fresh (hn.liftFin m) (h.liftFin m) (i := Sigma.snd) (Num.finIndex Γ m)
  have hu : PermList Γ (fun a => (xs a).map id) := by simpa only [List.map_id] using h
  have hv := keep_column (l := xs) (fun _ => id) (fun _ => id) hn hu hf
  apply Word.congr hv
  intro a
  exact congrArg (Codec.permutation _).list.put
    ((Last.map id (xs a)).trans (congrArg List.dedup (List.map_id _)))

theorem raw (hn : Num Γ n) (hg : PermList Γ gs) (h : PermList Γ xs) :
    PermList Γ (fun a => Enumeration.raw (gs a) (xs a)) := by
  let m := fun a => (xs a).length
  let l := fun z : Σ a, Fin (m a) => m z.1
  have e := h.entries hn
  have k := hn.liftFin m
  have inv := h.map (f := fun _ x => x⁻¹) (e.inv k)
  have prod := h.cross h (f := fun _ x y => x*y)
    ((h.liftFin m).map (f := fun z y => (xs z.1).get z.2 * y)
      ((e.liftFin l).mul ((h.liftFin m).entries k) (k.liftFin l)))
  exact (hg.append (h.append (inv.append prod))).cons (Scan.Table.identity hn)

theorem next {G : Type} [Group G] [DecidableEq G] {n : ℕ} (φ : G →* Perm n)
    (inj : Function.Injective φ) (s : List G) (i : ℕ) :
    (Enumeration.raw (s.map φ) ((Enumeration.words s i).map φ)).dedup =
      (Enumeration.words s (i+1)).map φ := by
  rw [Enumeration.words, ← List.dedup_map_of_injective inj]
  simp only [Enumeration.raw, List.map_cons, List.map_append, List.map_flatMap,
    List.flatMap_map, List.map_map, Function.comp_def, map_one, map_inv, map_mul]

theorem enumerate {G : α → Type} [∀ a, Group (G a)] [∀ a, DecidableEq (G a)]
    [∀ a, Finite (G a)] (φ : ∀ a, G a →* Perm (n a)) (inj : ∀ a, Function.Injective (φ a))
    (hn : Num Γ n) (hb : Num Γ B) (hc : ∀ a, Nat.card (G a) ≤ B a) (s : ∀ a, List (G a))
    (h : PermList Γ (fun a => (s a).map (φ a))) :
    PermList Γ (fun a => (Enumeration.words (s a) (B a)).map (φ a)) := by
  let l := fun a i => (Enumeration.words (s a) i).map (φ a)
  let v := fun a i => (Codec.permutation (n a)).list.put (l a i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have start : PermList Γ (fun a => l a 0) := by
    simp only [l, Enumeration.words, List.map_cons, map_one, List.map_nil]
    exact (PermList.empty n).cons (Scan.Table.identity hn)
  have curr : PermList Δ (fun z => l z.1 z.2) := Word.input Δ none
  have gen : PermList Δ (fun z => (s z.1).map (φ z.1)) := Word.pull h Prod.fst some (fun _ _ => rfl)
  have size : Num Δ (fun z => n z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
  have step := dedup size (raw size gen curr)
  have one := hn.add (Num.const _ 1)
  have bound := (hb.add (Num.const _ 1)).add (hb.mul (one.mul one))
  refine Word.iterate (v := v) start hb (Word.congr step ?_) bound ?_
  · intro z
    exact congrArg (Codec.permutation _).list.put (next (φ z.1) (inj z.1) (s z.1) z.2)
  intro a i _
  have len : (l a i).length ≤ B a := by
    rw [show l a i = _ from rfl, List.length_map]
    exact (Enumeration.nodup _ _).length_le_natCard.trans (hc a)
  apply ((Codec.permutation (n a)).list_length_le _ ((n a+1)*(n a+1)) (fun g _ => ?_)).trans
  · exact Nat.add_le_add (Nat.add_le_add_right len _) (Nat.mul_le_mul_right _ len)
  · rw [← pow_two]
    exact Tables.Size.permutation le_rfl g

end GI.RAM.QuarticProjection
