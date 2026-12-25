module

public import GIReduce.Abelian.Heavy.Central.Symbols

@[expose] public section

/-!
# What the symbol action detects

The kernel consists of the cover elements whose conjugation fixes every
simple projection pointwise. Its restriction to the lifted subgroup
cuts out the intersection of all the projected kernels.
-/

namespace GI.Abelian.Heavy.Compute.Central.Board

open GI.Faithful.Rows Subgroup Function

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
  (F : Board G X) (g : G)

theorem fixes_projections (hm : F.marked g = 1) (i : F.Index) (w : F.W) :
    F.proj i (MulAut.conjNormal g w) = F.proj i w := by
  let a : (F.alphabet i).Index := ⟨0, (F.alphabet i).positive⟩
  have hi : F.move g i = i :=
    congrArg (fun u : Equiv.Perm F.Mark => (u ⟨i, a⟩).1) hm
  obtain ⟨e, he⟩ := F.fixed_iso g i hi
  have heq : (F.alphabet i).perm e = 1 := by
    apply Equiv.ext
    intro j
    apply (F.alphabet i).nodup.injective_get
    rw [Alphabet.get_perm]
    ext t
    obtain ⟨v, rfl⟩ := e.surjective t
    obtain ⟨u, rfl⟩ := F.factors.onto i v
    refine (Finset.mem_map' e.toEquiv.toEmbedding).trans ?_
    rw [he]
    exact (F.fixed_signal g hm ⟨i, j⟩ u).symm
  have hid : e = 1 := (F.alphabet i).faithful (heq.trans (map_one _).symm)
  exact (he w).symm.trans (congrArg (fun f : MulAut _ => f (F.proj i w)) hid)

theorem marked_iff :
    F.marked g = 1 ↔ ∀ (i : F.Index) (w : F.W), F.proj i (MulAut.conjNormal g w) = F.proj i w := by
  refine ⟨F.fixes_projections g, fun h => ?_⟩
  have hi (i : F.Index) : F.move g i = i := by
    apply F.factors.injective
    apply Subgroup.ext
    intro w
    change F.proj (F.move g i) w = 1 ↔ F.proj i w = 1
    rw [← h (F.move g i) w]
    exact F.move_kernel g i w
  apply Equiv.ext
  intro p
  change F.shift g p = p
  apply F.mark_eq (hi p.1)
  ext x
  obtain ⟨w, rfl⟩ := (MulAut.conjNormal g : MulAut F.W).surjective x
  rw [F.signal_shift]
  change F.proj p.1 w ∈ (F.alphabet p.1).points.get p.2 ↔
    F.proj p.1 (MulAut.conjNormal g w) ∈ (F.alphabet p.1).points.get p.2
  rw [h]

theorem inner_iff (w : F.W) :
    F.marked w.val = 1 ↔ ∀ i, F.proj i w = 1 := by
  have ht (i : F.Index) (v : F.W) : F.proj i (MulAut.conjNormal w.val v) =
      MulAut.conj (F.proj i w) (F.proj i v) := by
    change F.proj i (w * v * w⁻¹) = _
    rw [map_mul, map_mul, map_inv, MulAut.conj_apply]
  rw [F.marked_iff]
  constructor
  · intro h i
    apply Simple.conj_injective
    rw [map_one]
    ext t
    obtain ⟨v, rfl⟩ := F.factors.onto i t
    exact (ht i v).symm.trans (h i v)
  · intro h i v
    rw [ht, h, map_one, MulAut.one_apply]

end GI.Abelian.Heavy.Compute.Central.Board
