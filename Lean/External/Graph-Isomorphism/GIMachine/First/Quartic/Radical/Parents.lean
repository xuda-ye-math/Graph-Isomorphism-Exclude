module

public import GIMachine.First.Quartic.Restriction.Wire
public import GIMachine.First.Direct.Extension.Columns
public import GIMachine.First.Parent.Locate

@[expose] public section

/-!
# Recovering cluster permutations from point permutations

For a cluster, take the first point with that parent. Apply the visible
permutation and read the parent of the result. Equivariance identifies
the output independently of the choice of the point.
-/

namespace GI.RAM.First.Quartic.Transitive

open Formula GI.Tables GI.Faithful

theorem locate_parent {H : Type} [Group H] {n m : ℕ}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (P : Layer ρ σ) (y : Fin m) :
    ∃ x : Fin n, Parent.locate n
      (Parent.lookup (Codec.nat.put m ++ Restriction.parents P)) y.val = x.val ∧ P.parent x = y := by
  let f := Parent.lookup (Codec.nat.put m ++ Restriction.parents P)
  have e (i : Fin n) : f i.val = (P.parent i).val := by
    rw [show f i.val = field (Codec.nat.put m ++ Restriction.parents P) (i.val+2)
      from rfl,field_succ]
    exact field_vector _ _
  obtain ⟨j,hj⟩ := P.covers y
  obtain ⟨i,hi,h'⟩ := Parent.locate_spec (n := n) (f := f) (v := y.val)
    ⟨j,(e j).trans (congrArg Fin.val hj)⟩
  exact ⟨i,hi,Fin.ext ((e i).symm.trans h')⟩

variable {α : Type} {Γ : Context α} {d p n m : α → ℕ}
    {H : α → Type} [∀ i, Group (H i)]
    {ρ : ∀ i, RightAction (H i) (Fin (n i))} {σ : ∀ i, RightAction (H i) (Fin (m i))}
    (P : ∀ i, Layer (ρ i) (σ i))
    (hn : Num Γ n) (hm : Num Γ m) (h : Word Γ (fun i => Restriction.parents (P i)))

include hn hm h

theorem parent_perm (g : ∀ i, H i)
    (hg : Scan.Table Γ (fun i => (ρ i).toPerm (g i))) :
    Scan.Table Γ (fun i => (σ i).toPerm (g i)) := by
  apply Scan.table hm
  choose x hx he using fun z : Σ i, Fin (m i) => locate_parent (P z.1) z.2
  have loc := Parent.locate_num (hn.liftFin m) ((hm.put.append h).liftFin m) (Num.finIndex Γ m)
  have img := (hg.liftFin m).apply (j := x) (loc.congr hx)
  apply ((h.liftFin m).field (img.add (Num.const _ 1))).congr
  intro z
  rw [Restriction.parents,field_vector]
  change ((P z.1).parent ((ρ z.1).act (x z) (g z.1)⁻¹)).val = _
  rw [(P z.1).respects,he]
  rfl

theorem parent_batch (R : ∀ i, Numbered (d i) (p i) (H i))
    (hp : Num Γ p)
    (hs : Scan.Batch Γ (fun i => (R i).gens.map ((R i).action.prod (ρ i).toPerm))) :
    Scan.Batch Γ (fun i => (R i).gens.map ((R i).action.prod (σ i).toPerm)) := by
  let l := fun i => (R i).gens
  let t := fun i => (l i).length
  have ht : Num Γ t := hs.count.congr (fun i => List.length_map _)
  have first : Image.PermList Γ (fun i => (l i).map (R i).action) := by
    apply Word.congr (Direct.Extension.left hp hn hs)
    intro i
    dsimp only
    rw [List.map_map]
    rfl
  have second : Image.PermList Γ (fun i => (l i).map (ρ i).toPerm) := by
    apply Word.congr (Direct.Extension.right hp hn hs)
    intro i
    dsimp only
    rw [List.map_map]
    rfl
  have point := Atom.Probe.entries (l := l) (f := fun i => (ρ i).toPerm) second hn
  have parent := parent_perm (Γ := Γ.bindFin t) (fun z => P z.1)
    (hn.liftFin t) (hm.liftFin t) (h.liftFin t) (fun z => (l z.1).get z.2) point
  have upper := Atom.Probe.mapTables (l := l) (fun i => (σ i).toPerm) ht parent
  exact Direct.Extension.paired l (fun i => (R i).action) (fun i => (σ i).toPerm)
    hp hm first upper

end GI.RAM.First.Quartic.Transitive
