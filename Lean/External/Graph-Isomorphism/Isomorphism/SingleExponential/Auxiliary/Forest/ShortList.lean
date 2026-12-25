module

public import GIReduce.Auxiliary.SingleExponential.Forest.ShortList
public import Isomorphism.SingleExponential.Auxiliary.Forest.ShortMasks
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.First
public import GIMachine.Quartic.Solvable.Selection.Cosets

@[expose] public section

/-!
# Computing the short generators and their right cosets

Filter the numbered candidates by membership in the supplied generator
group. Use the resulting ordered list in the coset search. Both caps
are fixed powers of the supplied degree budget.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.ShortRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open First.Affine.Chart GI.Auxiliary.SingleExponential.Forest GI.Position.Batches
open scoped Classical

abbrev board {X : Type} [Fintype X] [DecidableEq X] (d : Tables.Subset.Domain X) :
    Cover.Board where
  X := X
  d := d

abbrev action {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (π : G →* Equiv.Perm X) (d : Tables.Subset.Domain X) := (table (board d)).comp π

variable {α : Type} {Γ : Context α} {G X : α → Type}
    [∀ i, Group (G i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (π : ∀ i, G i →* Equiv.Perm (X i)) (hinj : ∀ i, Function.Injective (π i))
    (d : ∀ i, Tables.Subset.Domain (X i)) (l : ∀ i, List (G i))
    (hl : ∀ i, listGroup (l i) = ⊤) (hs : Num Γ (fun i => Fintype.card (X i)))
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hg : PermList Γ (fun i => (l i).map (action (π i) (d i))))

include hl hs hb hg

theorem accepted :
    PermList Γ (fun i => (ShortList.accepted (π i) (d i)).map (table (board (d i)))) := by
  let A := fun i => board (d i)
  let c := fun i => ShortList.candidates (d i)
  let f := fun i => table (A i)
  let n := fun i => (c i).length
  have t := candidates A hs hb
  apply SelectionRAM.filter f c (fun i g => decide (g ∈ (π i).range)) hs t
  have m := Atom.Probe.entries (l := c) (f := fun i => f i) t hs
  apply ((hg.liftFin n).member m (hs.liftFin n)).congr
  intro z
  dsimp only [action]
  rw [listGroup_map,hl,Subgroup.map_top,MonoidHom.range_comp,
    Subgroup.mem_map_iff_mem (show Function.Injective (f z.1) from
      (A z.1).rank.permCongrHom.injective),decide_eq_true_eq]

theorem short : PermList Γ (fun i =>
    (ShortList.short (π i) (hinj i) (d i)).map (action (π i) (d i))) := by
  apply Word.congr (accepted π d l hl hs hb hg)
  intro i
  dsimp only
  rw [← ShortList.map_short _ (hinj i),List.map_map]
  rfl

theorem representatives : PermList Γ (fun i =>
    (ShortList.representatives (π i) (hinj i) (d i) (l i) (hl i)).map (action (π i) (d i))) := by
  let f := fun i => action (π i) (d i)
  let : ∀ i, Finite (G i) := fun i => Finite.of_injective _ (hinj i)
  have t := short π hinj d l hl hs hb hg
  refine Solvable.Selection.tails_word (fun i => shortGroup (π i)) f l
    (fun i => ShortList.check (π i) (hinj i) (d i))
    (fun i => ShortList.check_iff (π i) (hinj i) (d i)) hs (cap hb 242) hg
    (fun i => short_index _ (hinj i)) ?_
  intro β Δ e k he x y hx hy
  have m := hs.pull e k he
  apply (PermList.member (Word.pull t e k he) (hx.mul (hy.inv m) m) m).congr
  intro z
  have hf : Function.Injective (f (e z)) :=
    (board (d (e z))).rank.permCongrHom.injective.comp (hinj (e z))
  dsimp only
  rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem hf,ShortList.generated_short]
  exact congrArg bit (propext (cosets_iff _ _ _).symm)

end GI.RAM.Auxiliary.SingleExponential.ShortRAM
