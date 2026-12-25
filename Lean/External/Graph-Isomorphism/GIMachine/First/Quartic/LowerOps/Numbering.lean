module

public import GIMachine.First.Quartic.LowerOps.Transport
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Numbering the upper orbits

The numbering in the layer uses the deduplicated list of class codes,
whose order is that of their last occurrences. Within a given fiber the
chosen child is its least row. These two orderings need not coincide.
-/

namespace GI.RAM.First.Quartic.LowerOps

open Formula GI.Tables Image
open Affine.Transversal (Job)
open Atom.General.Orbits (Later witness)

abbrev code (z : Job) :=
  letI := Fixed.OrbitLayer.test z.ρ z.A.upper z.A.high
  BlockIndex.code (z.ρ.orbitPartition z.U)

theorem same_code (z : Job) (a b : Fin z.n) :
    z.p.layer.parent a = z.p.layer.parent b ↔ code z a = code z b := by
  let := Fixed.OrbitLayer.test z.ρ z.A.upper z.A.high
  exact (z.p.same a b).trans (BlockIndex.code_eq (z.ρ.orbitPartition z.U) a b).symm

theorem child_min (z : Job) (a : Fin z.p.count) (i : Fin z.n)
    (hi : z.p.layer.parent i = a) : (z.p.child a).val ≤ i.val := by
  obtain ⟨j, rfl⟩ := z.p.layer.child_index a hi
  have hs : (z.p.layer.children a).points.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange z.n).filter _
  let k : (z.p.layer.children a).Index := ⟨0, z.p.layer.positive a⟩
  have hk : k ≤ j := Nat.zero_le _
  rcases hk.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (List.pairwise_iff_get.mp hs k j lt).le

namespace Data

variable {α : Type} {Γ : Context α} {z : α → Job} (h : Data Γ z)
include h

theorem later (i j : ∀ a, Fin (z a).n) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit (Later (code (z a)) (i a) (code (z a) (j a)))) := by
  let n := fun a => (z a).n
  have hk := Num.finIndex Γ n
  have hm : Num (Γ.bindFin n) (fun b => bit (i b.1 < b.2)) := by
    apply ((hi.liftFin n).iteLt hk (Num.const _ 1) (Num.const _ 0)).congr
    intro b
    split
    · exact (bit_true (show i _ < _ from ‹_›)).symm
    · exact (bit_false (show ¬ i _ < _ from ‹_›)).symm
  have he := (h.liftFin n).inside (a := Sigma.snd) (b := fun b => j b.1) hk (hj.liftFin n)
  apply (witness h.rows (fun a k => i a < k ∧ (z a).p.layer.parent k =
    (z a).p.layer.parent (j a)) (bit_and hm he)).congr
  intro a
  simp only [Later, same_code]

theorem retained :
    Num (Γ.bindFin fun a => (z a).n) (fun b =>
      bit (¬Later (code (z b.1)) b.2 (code (z b.1) b.2))) := by
  let n := fun a => (z a).n
  have hk := Num.finIndex Γ n
  exact bit_not ((h.liftFin n).later Sigma.snd Sigma.snd hk hk)

theorem parents :
    Num Γ (fun a => (z a).p.count) := by
  let f := fun a => code (z a)
  apply (Num.sumFin h.rows (f := fun a i => bit (¬Later (f a) i (f a i))) h.retained).congr
  intro a
  rw [Atom.General.Orbits.count, List.ofFn_eq_map]
  rfl

theorem parent {j : ∀ a, Fin (z a).n} (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => ((z a).p.layer.parent (j a)).val) := by
  let f := fun a => code (z a)
  let n := fun a => (z a).n
  have ht := (h.liftFin n).later Sigma.snd (fun b => j b.1) (Num.finIndex Γ n) (hj.liftFin n)
  apply (Num.sumFin h.rows (f := fun a i =>
    bit (¬Later (f a) i (f a i) ∧ Later (f a) i (f a (j a)))) (bit_and h.retained ht)).congr
  intro a
  rw [Atom.General.Orbits.rank _ _ (List.mem_ofFn.mpr ⟨j a,rfl⟩), List.ofFn_eq_map]
  rfl

theorem child {j : ∀ a, Fin (z a).p.count} (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => ((z a).p.child (j a)).val) := by
  let n := fun a => (z a).n
  have hp := (h.liftFin n).parent (j := Sigma.snd) (Num.finIndex Γ n)
  refine firstFin h.rows (p := fun a i => (z a).p.layer.parent i = j a) ?_
    (fun a => (z a).p.child (j a)) (fun a => (z a).p.child_parent (j a))
    (fun a i hlt hi => Nat.not_le_of_gt hlt (child_min _ _ _ hi))
  apply (hp.iteEq (hj.liftFin n) (Num.const _ 1) (Num.const _ 0)).congr
  intro b
  split
  · exact (bit_true (Fin.ext ‹_›)).symm
  · exact (bit_false (Fin.ne_of_val_ne ‹_›)).symm

end Data

end GI.RAM.First.Quartic.LowerOps
