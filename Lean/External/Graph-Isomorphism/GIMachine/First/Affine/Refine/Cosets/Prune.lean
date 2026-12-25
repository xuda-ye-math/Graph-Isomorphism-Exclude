module

public import GIMachine.First.Affine.Refine.Cosets.Compare
public import GIMachine.First.Scan.Prune

@[expose] public section

/-!
# The ordered coset pruning pass

The first occurrence bit serves twice, once for the output count and
once to emit the corresponding representative. Both passes run on
the same input and use the visible lower generators.
-/

noncomputable section

namespace GI.RAM.First.Affine.Refine.Cosets

open Formula GI.Tables.Fixed Image

variable {α : Type} {Γ : Context α} {D K : α → ℕ}
    {X : (a : α) → ImageTask (D a) (K a)}
    {L : (a : α) → Node (X a)}
    {xs : (a : α) → List (X a).P}

theorem each_fresh (h : Image.Data Γ X) (hb : Given Γ X L) (hl : Visible Γ X xs) :
    Num (Γ.bindFin fun a => (xs a).length)
      (fun z => bit (fresh (L z.1) (xs z.1) z.2)) := by
  let m := fun a => (xs a).length
  exact fresh_num (D := fun z : Σ a, Fin (m a) => D z.1)
    (K := fun z => K z.1) (X := fun z => X z.1) (L := fun z => L z.1)
    (xs := fun z => xs z.1) (Γ := Γ.bindFin m)
    (h.liftFin m) (PermList.liftFin hb m) (PermList.liftFin hl m)
    (fun z => z.2) (Num.finIndex Γ m)

theorem values (h : Image.Data Γ X) (hl : Visible Γ X xs) :
    Scan.Table (Γ.bindFin fun a => (xs a).length) (fun z => ((xs z.1).get z.2).val) := by
  let m := fun a => (xs a).length
  exact Image.Data.entry (d := fun z : Σ a, Fin (m a) => D z.1)
    (k := fun z => K z.1) (x := fun z => X z.1) (l := fun z => xs z.1)
    (Γ := Γ.bindFin m) (h.liftFin m) (PermList.liftFin hl m)
    (i := fun z => z.2) (Num.finIndex Γ m)

theorem pruned (h : Image.Data Γ X) (hb : Given Γ X L) (hl : Visible Γ X xs) :
    Visible Γ X (fun a => prune (L a) (xs a)) := by
  let m := fun a => (xs a).length
  let Δ := Γ.bindFin m
  let c := fun a (g : (X a).P) => (Codec.permutation (X a).b).put g.val
  have f := each_fresh h hb hl
  have counts : Num Δ (fun z => (pick (L z.1) (xs z.1) z.2).length) := by
    apply f.congr
    intro z
    by_cases e : fresh (L z.1) (xs z.1) z.2
    · rw [bit_true e,pick_yes _ _ _ e]; rfl
    · rw [bit_false e,pick_no _ _ _ e]; rfl
  have data : Word Δ (fun z => (pick (L z.1) (xs z.1) z.2).flatMap (c z.1)) := by
    apply (Word.iteEq f (Num.const Δ 1) (values h hl) (Word.const Δ [])).congr
    intro z
    dsimp only
    by_cases e : fresh (L z.1) (xs z.1) z.2
    · rw [ite_eq_left (bit_true e),pick_yes _ _ _ e,List.flatMap_singleton]
    · rw [ite_eq_right (mt (bit_eq _).mp e),pick_no _ _ _ e]
      rfl
  have n := Image.Data.count hl
  have length := Num.sumFin n (f := fun a i => (pick (L a) (xs a) i).length) counts
  have body := Word.tabulateFin n (f := fun a i => (pick (L a) (xs a) i).flatMap (c a)) data
  apply (length.put.append body).congr
  intro a
  change _ = Codec.nat.put ((prune (L a) (xs a)).map (X a).P.subtype).length ++
    ((prune (L a) (xs a)).map (X a).P.subtype).flatMap (Codec.permutation (X a).b).put
  rw [List.length_map,List.flatMap_map,prune_pick,List.length_flatten,List.map_ofFn,
    Fin.sum_ofFn,Scan.flatten_bits,List.map_ofFn]
  rfl

end GI.RAM.First.Affine.Refine.Cosets
