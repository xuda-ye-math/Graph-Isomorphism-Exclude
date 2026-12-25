module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paint
public import GIReduce.Auxiliary.SingleExponential.Operators.Domain
public import Isomorphism.SingleExponential.Auxiliary.Forest.ShortList
public import Isomorphism.First.Enumeration.Mixed.Atoms.Signal

@[expose] public section

/-!
# Computing the oriented stabilizer test

First compare the word at every point with the word at its image.
When all agree, masking the permutation to one color class is legal.
Test the signs of these masks in the original letter order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.PaintRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators.PaintOrder
open GI.Position.Equalizer GI.Position.Batches.Mixed Equiv First.Quartic.LabelScheme

abbrev table {X : Type} [Fintype X] [DecidableEq X] (d : Tables.Subset.Domain X) :=
  (Ordered.number d).permCongrHom.toMonoidHom

private theorem table_apply {X : Type} [Fintype X] [DecidableEq X] (d : Tables.Subset.Domain X)
    (g : Perm X) (j : Fin (Fintype.card X)) :
    table d g j = Ordered.number d (g ((Ordered.number d).symm j)) := rfl

private theorem table_sign {X : Type} [Fintype X] [DecidableEq X] (d : Tables.Subset.Domain X)
    (g : Perm X) : Perm.sign (table d g) = Perm.sign g :=
  Perm.sign_permCongr _ _

private theorem reindex {X : Type} [Fintype X] [DecidableEq X] (d : Tables.Subset.Domain X)
    (p : X → Prop) :
    (∀ j, p ((Ordered.number d).symm j)) ↔ ∀ x, p x :=
  (Ordered.number d).symm.surjective.forall.symm

variable {α : Type} {Γ : Context α} {X : α → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (d : ∀ i, Tables.Subset.Domain (X i)) (c : ∀ i, Coloring.Tests (X i))
    (h : Word Γ (fun i => code (d i) (c i))) (hs : Num Γ (fun i => Fintype.card (X i)))
    (g : ∀ i, Perm (X i)) (hg : Scan.Table Γ (fun i => table (d i) (g i)))

include h hs hg

theorem ordinary : Num Γ (fun i => bit (Coloring.Preserves (c i).val (g i))) := by
  let s := fun i => Fintype.card (X i)
  let x := fun z : Σ i, Fin (s i) => (Ordered.number (d z.1)).symm z.2
  let j := Num.finIndex Γ s
  have atX := color (fun z => d z.1) (fun z => c z.1) (h.liftFin s) x
    (j.congr fun z => congrArg Fin.val ((Ordered.number _).apply_symm_apply z.2).symm)
  have atG := color (fun z => d z.1) (fun z => c z.1) (h.liftFin s)
    (fun z => g z.1 (x z)) ((hg.liftFin s).apply (j := Sigma.snd) j)
  apply (bit_forall (q := fun i j => (c i).val (g i (x ⟨i,j⟩)) = (c i).val (x ⟨i,j⟩)) hs
    (Affine.Principal.equal_num atG atX)).congr
  exact fun i => congrArg bit (propext (reindex (d i) (fun y => (c i).val (g i y) = (c i).val y)))

theorem masked (hp : ∀ i, Coloring.Preserves (c i).val (g i)) (a : ∀ i, X i)
    (ha : Num Γ (fun i => (Ordered.number (d i) (a i)).val)) :
    Scan.Table Γ (fun i => table (d i)
      (mask (g i) (Coloring.part (c i).val (a i)) ((hp i).stable _))) := by
  let s := fun i => Fintype.card (X i)
  let x := fun z : Σ i, Fin (s i) => (Ordered.number (d z.1)).symm z.2
  have j := Num.finIndex Γ s
  have atX := color (fun z => d z.1) (fun z => c z.1) (h.liftFin s) x
    (j.congr fun z => congrArg Fin.val ((Ordered.number _).apply_symm_apply z.2).symm)
  have atA := (color d c h a ha).liftFin s
  have e := Affine.Principal.equal_num atX atA
  apply Scan.table hs
  apply (e.iteEq (Num.const _ 1) ((hg.liftFin s).apply (j := Sigma.snd) j) j).congr
  intro z
  simp only [bit_eq]
  split
  · rename_i eq
    rw [table_apply,table_apply,mask_in _ ((Coloring.mem_part (a z.1) (x z)).mpr eq)]
  rename_i ne
  rw [table_apply,mask_out _ (mt (Coloring.mem_part (a z.1) (x z)).mp ne),Equiv.apply_symm_apply]

theorem parity (hp : ∀ i, Coloring.Preserves (c i).val (g i)) :
    Num Γ (fun i => bit (∀ x, Perm.sign (mask (g i) (Coloring.part (c i).val x)
      ((hp i).stable _)) = 1)) := by
  let s := fun i => Fintype.card (X i)
  let x := fun z : Σ i, Fin (s i) => (Ordered.number (d z.1)).symm z.2
  have t := masked (Γ := Γ.bindFin s) (X := fun z => X z.1) (fun z => d z.1) (fun z => c z.1) (h.liftFin s) (hs.liftFin s)
    (fun z => g z.1) (hg.liftFin s) (fun z => hp z.1) x
    ((Num.finIndex Γ s).congr fun z => congrArg Fin.val ((Ordered.number _).apply_symm_apply z.2).symm)
  apply (bit_forall (q := fun i j => Perm.sign (table (d i) (mask (g i)
    (Coloring.part (c i).val (x ⟨i,j⟩)) ((hp i).stable _))) = 1)
    hs (Atoms.positive (hs.liftFin s) t)).congr
  intro i
  apply congrArg bit
  apply propext
  refine Iff.trans (forall_congr' fun j => ?_) (reindex (d i) (fun y =>
    Perm.sign (mask (g i) (Coloring.part (c i).val y) ((hp i).stable _)) = 1))
  rw [table_sign]

theorem oriented : Num Γ (fun i => bit (g i ∈ Coloring.oriented (c i).val)) := by
  let P := fun i => Coloring.Preserves (c i).val (g i)
  refine cases_word (P := P) (ordinary d c h hs g hg) ?_ ?_
  · apply (parity (Γ := Γ.reindex (@Subtype.val α P))
      (fun i => d i.val) (fun i => c i.val) (h.reindex Subtype.val) (hs.reindex Subtype.val)
      (fun i => g i.val) (hg.reindex Subtype.val) (fun i => i.property)).ones.congr
    intro i
    dsimp only
    rw [Coloring.mem_oriented]
    exact congrArg (fun p => ones (bit p)) (propext ⟨fun e => ⟨i.property,e⟩,fun e => e.choose_spec⟩)
  apply (Word.const _ (ones 0)).congr
  intro i
  dsimp only
  rw [bit_false (fun e => i.property (Coloring.preserves e))]

omit h hg in
theorem swaps : PermList Γ (fun i => (Roster.swaps (d i).points).map (table (d i))) := by
  let A := fun i => ShortRAM.board (d i)
  have u : Cover.Shown Γ A (fun _ => Finset.univ) := by
    apply Word.congr (QuarticProjection.Listed.Spread.full hs)
    intro i
    have he : (A i).image Finset.univ = Finset.univ :=
      Finset.ext fun j => by rw [Cover.Board.member]; simp
    exact congrArg QuarticProjection.Listed.mask he.symm
  apply Word.congr (ShortRAM.swaps A (fun _ => Finset.univ) u)
  intro i
  simp only [Forest.ShortList.swaps,Tables.Subset.Domain.inside,Finset.mem_univ,
    decide_true]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]

omit hg in
theorem tails (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) :
    PermList Γ (fun i => (packet (d i) (c i)).tails.map (table (d i))) := by
  refine Solvable.Selection.tails_word (fun i => Coloring.oriented (c i).val)
    (fun i => table (d i)) (fun i => Roster.swaps (d i).points) (fun i => check (c i))
    (fun i => check_iff (c i)) hs (ShortRAM.cap hb 4002) (swaps d hs)
    (fun i => index_bound (c i)) ?_
  intro β Δ e k he x y hx hy
  have t := hs.pull e k he
  have v : Scan.Table Δ (fun i => table (d (e i)) (x i * (y i)⁻¹)) :=
    Word.congr (hx.mul (hy.inv t) t) (fun i => by simp only [map_mul,map_inv])
  apply (oriented (fun i => d (e i)) (fun i => c (e i)) (h.pull e k he) t
    (fun i => x i * (y i)⁻¹) v).congr
  exact fun i => congrArg bit (propext (GI.Position.Batches.cosets_iff _ _ _).symm)

end GI.RAM.Auxiliary.SingleExponential.PaintRAM
