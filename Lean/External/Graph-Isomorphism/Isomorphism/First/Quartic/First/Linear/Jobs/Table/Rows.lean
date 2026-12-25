module

public import Isomorphism.First.Alternative.Short.Number.Shape
public import Isomorphism.First.Alternative.Short.Pullback.Coset
public import Isomorphism.First.Caller.Resolve.Wires
public import GIReduce.Bound.Ordinary.Table.Substitute

@[expose] public section

/-!
# Reading the two wreath coordinates of a table reply

The short port gives two numbered wreath permutations with separate
copies of the block points. A table question uses one copy of the
block points and the sum of the two base domains inside every block.
Reading a destination row requires the inverse outer permutation.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.ShortRead GI.Faithful GI.Tables

variable {α : Type} {Γ : Context α}

theorem rows {s q d : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (z : ∀ i, Wreath (G i) (Fin (q i)))
    (hs : Num Γ s) (hq : Num Γ q)
    (hz : Scan.Table Γ (fun i => Blocks.number (R i) (q i) (z i))) :
    ShortRead.Row Γ (fun i => (fun j => (R i).action ((z i).base j),(z i).outer)) := by
  have top : Scan.Table Γ (fun i => (z i).outer) := by
    apply Scan.table hq
    apply ((hz.liftFin q).apply (j := fun v => Blocks.top (s v.1) v.2)
      (Num.finIndex Γ q)).congr
    intro v
    rw [Blocks.number_top]
    rfl
  refine ⟨top,?_⟩
  let m := fun v : (i : α) × Fin (q i) => s v.1
  let atSource := fun v : (i : α) × Fin (q i) => (z v.1).outer⁻¹ v.2
  have source := ((top.inv hq).liftFin q).apply (j := Sigma.snd) (Num.finIndex Γ q)
  have pos := ((hq.liftFin q).liftFin m).add
    ((((hs.liftFin q).mul source).liftFin m).add (Num.finIndex _ m))
  have addr : Num ((Γ.bindFin q).bindFin m)
      (fun v => (Blocks.point (atSource v.1) v.2).val) :=
    pos.congr (fun v => (Blocks.point_val _ _).symm)
  have value := ((hz.liftFin q).liftFin m).apply (j := fun v =>
    Blocks.point (atSource v.1) v.2) addr
  have off := ((hq.liftFin q).add ((hs.liftFin q).mul (Num.finIndex Γ q))).liftFin m
  apply Scan.table (hs.liftFin q)
  apply (value.sub off).congr
  intro v
  dsimp only [atSource]
  rw [Blocks.number_point,show (z v.1.1).outer ((z v.1.1).outer⁻¹ v.1.2) = v.1.2 from
    (z v.1.1).outer.apply_symm_apply _,Blocks.point_val]
  omega

theorem halves {m n : α → ℕ} {p : ∀ i, Perm (m i)} {q : ∀ i, Perm (n i)}
    (hm : Num Γ m) (hn : Num Γ n)
    (h : Scan.Table Γ (fun i => Lift.block (m i) (n i) (p i,q i))) :
    Scan.Table Γ p ∧ Scan.Table Γ q := by
  refine ⟨Atom.Pointwise.left_table hm h (fun i => Lift.left (p i,q i)),?_⟩
  apply Scan.table hn
  have j := (hm.liftFin n).add (Num.finIndex Γ n)
  apply (((h.liftFin n).apply (j := fun z => Fin.natAdd (m z.1) z.2) j).sub
    (hm.liftFin n)).congr
  intro z
  rw [Lift.right]
  exact Nat.add_sub_cancel_left _ _

theorem components {d : α → ℕ} {r : ∀ i, Short (d i)}
    (shape : Shape Γ r) (z : ∀ i, (r i).Source)
    (h : Scan.Table Γ (fun i => (r i).onSource (z i))) :
    ShortRead.Row Γ (fun i => Faithful.Packet.row ((r i).first (z i))) ∧
      ShortRead.Row Γ (fun i => Faithful.Packet.row ((r i).second (z i))) := by
  let p := fun i => (r i).onTop ((r i).first (z i))
  let q := fun i => (r i).onLocal ((r i).second (z i))
  obtain ⟨hl,hr⟩ := halves (p := p) (q := q) shape.topDegree shape.localDegree h
  exact ⟨rows (fun i => topNumber (r i)) (fun i => (r i).first (z i)) shape.top shape.blocks hl,
    rows (fun i => localNumber (r i)) (fun i => (r i).second (z i)) shape.small shape.blocks hr⟩

end GI.Quartic.TableRAM
