module

public import GIMachine.Quartic.Solvable.Blocks.Interface
public import GIMachine.First.Maximal.Numbering
public import GIMachine.First.Atom.Rename.Labels

@[expose] public section

/-!
# Numbering the maximal partition of labels

The domain here need not be faithful. We run the maximal partition
search on its numbered permutations and compare the resulting indices
to the last-occurrence ordering of classes in the label list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Blocks

open Formula Image GI.FiniteAlgebra GI.FiniteAlgebra.Solvable

namespace Labels

open GI.Tables

variable (L : Labels)

abbrev R := GI.Blocks.partition L.ρ L.xs L.F.N.gens L.full

abbrev Y := Quotient L.R

abbrev ys : List L.Y := GI.Blocks.blockPoints L.ρ L.xs L.F.N.gens L.full

abbrev τ := GI.Blocks.blockAction L.ρ L.xs L.F.N.gens L.full L.F.N.generated

abbrev m := Fintype.card L.Y

theorem cover (y : L.Y) : y ∈ L.ys.dedup :=
  List.mem_dedup.mpr (GI.Blocks.blockPoints_cover _ _ _ _ y)

def number : L.Y ≃ Fin L.m :=
  Atom.View.number L.ys.dedup (List.nodup_dedup _) L.cover

def parent (i : Fin L.k) := (L.number (Quotient.mk L.R (L.e.symm i))).val

def numbered : Setoid (Fin L.k) where
  r i j := L.R (L.e.symm i) (L.e.symm j)
  iseqv := ⟨fun _ => L.R.refl _, L.R.symm, L.R.trans⟩

instance numberedDec : DecidableRel L.numbered.r :=
  fun i j => inferInstanceAs (Decidable (L.R (L.e.symm i) (L.e.symm j)))

theorem agrees (g : L.F.N.G) (x : Label L.B) :
    L.act g (L.e x) = L.e (L.ρ.toPerm g x) := by
  change L.e (L.ρ.toPerm g (L.e.symm (L.e x))) = _
  rw [Equiv.symm_apply_apply]

theorem moved (x : Label L.B) (g : L.F.N.G) :
    L.e (L.ρ.act x g) = (RightAction.ofPerm L.act).act (L.e x) g := by
  rw [RightAction.ofPerm_act,← map_inv,L.agrees,map_inv,L.ρ.inv_toPerm_apply]

theorem search (x y : Fin L.k) :
    (x,y) ∈ GI.Blocks.search (RightAction.ofPerm L.act) (List.finRange L.k) L.F.N.gens ↔
      L.numbered x y := by
  have h := First.Maximal.Same.search L.F.N.gens L.order L.moved (L.e.symm x) (L.e.symm y)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  exact h.symm

theorem parent_eq :
    BlockIndex.count L.numbered = L.m ∧ First.Maximal.parent L.numbered = L.parent := by
  let f := BlockIndex.code L.numbered ∘ L.e
  have eq (x y : Label L.B) : f x = f y ↔ Quotient.mk L.R x = Quotient.mk L.R y := by
    rw [show f x = BlockIndex.code L.numbered (L.e x) from rfl,
      show f y = BlockIndex.code L.numbered (L.e y) from rfl,
      BlockIndex.code_eq,Quotient.eq]
    change L.R (L.e.symm (L.e x)) (L.e.symm (L.e y)) ↔ L.R x y
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have h := Atom.Maximal.same_positions f (Quotient.mk L.R) eq L.xs
  have hd : (L.xs.map f).dedup = BlockIndex.distinct L.numbered := by
    rw [BlockIndex.distinct,BlockIndex.labels,← L.order,List.map_map]
  rw [hd] at h
  refine ⟨h.1.trans (Atom.View.list_size L.ys.dedup (List.nodup_dedup _) L.cover),?_⟩
  funext i
  have hh := h.2 (L.e.symm i)
  simp only [f, Function.comp_apply, Equiv.apply_symm_apply] at hh
  exact hh

end Labels

end GI.RAM.First.Quartic.Inflation.Solvable.Blocks
