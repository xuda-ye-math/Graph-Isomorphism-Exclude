module

public import Isomorphism.SingleExponential.Affine.Seed.Columns
public import GIMachine.Quartic.Affine.Seed.Matrix
public import Isomorphism.First.Alternative.Short.Pullback.Lifts

@[expose] public section

/-!
# Computing the lifted action in a local permutation chart

Paired sifting chooses a loop with the requested image. Its action
on every column is independent of the choice of lift. The ordered
chart generators are read in precisely the stabilizer list order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open GI.RAM.ShortRead
open GI.RAM.Auxiliary.SingleExponential
open scoped GI.Auxiliary.Scalar

section

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : GI.Vector.Affine.Job M} (w : x.Seed) (C : w.Chart (Origin w))

def lineJob (v t : localSpace w) : GI.RAM.Auxiliary.SingleExponential.Job where
  p := p
  G := C.map.range
  X := Fin C.n
  V := localSpace w × ZMod p
  C := ZMod p
  q := C.auxiliary v t
  n := C.n
  u := C.map.range.subtype
  faithful := C.map.range.subtype_injective

private theorem chart_generators_eq :
    ((w.localGens (Origin w)).map C.map.rangeRestrict).map C.map.range.subtype =
      (w.localGens (Origin w)).map C.map := by
  rw [List.map_map]
  rfl

end

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, GI.Vector.Affine.Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)
    {C : ∀ a, (w a).Chart (Origin (w a))}
    (hc : Presented Γ u x w C)

include h hc

set_option maxHeartbeats 550000 in
theorem lineGenerators :
    PermList Γ (fun a => (((w a).localGens (Origin (w a))).map
      (C a).map.rangeRestrict).map (C a).map.range.subtype) :=
  by
  apply Word.congr (h.localImages (n := fun i => (C i).n) (f := fun i => (C i).map) hc.2)
  intro a
  exact congrArg (Codec.permutation (C a).n).list.put (chart_generators_eq (w a) (C a)).symm

include hx

set_option maxHeartbeats 550000 in
theorem liftedColumn (g : ∀ i, (C i).map.range)
    (s : ∀ i, Fin (rank (w i)+1))
    (hg : Scan.Table Γ (fun i => (g i).val))
    (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => Elimination.row (probes (w i))
      ((C i).lineAction.act (g i) (unitColumn (w i) (s i)))) := by
  let src := fun i => (u i).comp (Loop (w i)).subtype
  let tgt := fun i => (C i).map.range.subtype
  let f := fun i => (C i).map.rangeRestrict
  let l := fun i => (w i).localGens (Origin (w i))
  let r := fun i => Lifts.preimage (src i) (tgt i) (f i) (l i) (g i)
  have hs' := fun i => (h.view i).some.faithful.comp (Loop (w i)).subtype_injective
  have ht' := fun i => (C i).map.range.subtype_injective
  have hr := Pullback.preimage (G := fun i => Loop (w i)) (H := fun i => (C i).map.range) src tgt hs' ht' f l h.degree hc.1
    h.localGens (h.localImages (n := fun i => (C i).n) (f := fun i => (C i).map) hc.2) g hg
  apply (h.moveColumn hx r hr s hs).congr
  intro i
  have mem : g i ∈ (listGroup (l i)).map (f i) := by
    dsimp only [l,f]
    rw [(w i).localGens_eq,Subgroup.map_top_of_surjective _
      (C i).map.rangeRestrict_surjective]
    exact Subgroup.mem_top _
  have eq := (Lifts.preimage_spec (src i) (tgt i) (hs' i) (ht' i) (f i) (l i) (g i) mem).2
  exact congrArg (Elimination.row (probes (w i))) ((C i).columns_of_lift (g i) (r i)
    (congrArg Subtype.val eq) (unitColumn (w i) (s i))).symm

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
