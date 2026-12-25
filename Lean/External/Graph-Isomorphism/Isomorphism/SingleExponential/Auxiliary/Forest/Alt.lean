module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Scan
public import Isomorphism.First.Enumeration.Mixed.Atoms.Signal
public import GIMachine.First.Direct.Mask.Search

@[expose] public section

/-!
# Recognizing a large alternating image

Parity is read on generators. For the other inclusion check the
products of two transpositions with a common letter. This covers all
three-cycles and uses just three loops over the child labels.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open First.Quartic.LabelScheme First.Affine.Chart.Letters TreeWire Equiv

private theorem alt_iff {X : Type} [Fintype X] [DecidableEq X] (H : Subgroup (Perm X)) :
    alternatingGroup X ≤ H ↔
      ∀ a b c : X, a ≠ b → b ≠ c → swap a b * swap b c ∈ H := by
  constructor
  · intro h a b c hab hbc
    exact h (by rw [Perm.mem_alternatingGroup,map_mul,Perm.sign_swap hab,
      Perm.sign_swap hbc,neg_mul_neg,one_mul])
  intro h
  rw [← Perm.closure_three_cycles_eq_alternating,Subgroup.closure_le]
  intro g hg
  change g.IsThreeCycle at hg
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < g.support.card from hg.card_support ▸ by decide)
  have hne := (Perm.mem_support.mp ha).symm
  rw [hg.eq_swap_mul_swap_iff_mem_support.mpr ha]
  exact h _ _ _ hne (g.injective.ne hne)

private theorem map_alt {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) :
    (alternatingGroup X).map e.permCongrHom.toMonoidHom = alternatingGroup Y := by
  ext g
  obtain ⟨r,rfl⟩ := e.permCongrHom.surjective g
  change e.permCongrHom.toMonoidHom r ∈ _ ↔ e.permCongr r ∈ _
  rw [Subgroup.mem_map_iff_mem (f := e.permCongrHom.toMonoidHom) e.permCongrHom.injective,
    Perm.mem_alternatingGroup,Perm.mem_alternatingGroup,Perm.sign_permCongr]

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {l : ∀ i, List (Perm (Fin (n i)))}

theorem even (hl : PermList Γ l) (hn : Num Γ n) :
    Num Γ (fun i => bit (listGroup (l i) ≤ alternatingGroup (Fin (n i)))) := by
  let m := fun i => (l i).length
  have ht := (hl.liftFin m).get (hn.liftFin m) (i := Sigma.snd) (Num.finIndex Γ m)
  have h := Atoms.positive (hn.liftFin m) ht
  apply (every (l := l) (p := fun _ g => g.sign = 1) hl.count h).congr
  intro i
  rw [listGroup,Subgroup.closure_le]
  exact congrArg bit (propext (forall_congr' fun _ => imp_congr_right fun _ =>
    Perm.mem_alternatingGroup.symm))

theorem containsAlt (hl : PermList Γ l) (hn : Num Γ n) :
    Num Γ (fun i => bit (alternatingGroup (Fin (n i)) ≤ listGroup (l i))) := by
  let m := fun z : Σ i, Fin (n i) => n z.1
  let r := fun z : Σ i, Fin (m i) => m z.1
  let a := fun z : Σ i, Fin (r i) => z.1.1.2
  let b := fun z : Σ i, Fin (r i) => z.1.2
  let c := fun z : Σ i, Fin (r i) => z.2
  have ha := ((Num.finIndex Γ n).liftFin m).liftFin r
  have hb := (Num.finIndex (Γ.bindFin n) m).liftFin r
  have hc := Num.finIndex ((Γ.bindFin n).bindFin m) r
  have hs := ((hn.liftFin n).liftFin m).liftFin r
  have left := Direct.Mask.swap (x := a) (y := b) hs ha hb
  have right := Direct.Mask.swap (x := b) (y := c) hs hb hc
  have mem := (((hl.liftFin n).liftFin m).liftFin r).member (left.mul right hs) hs
  have test := implies (bit_not (Direct.Mask.equal (x := a) (y := b) ha hb))
    (implies (bit_not (Direct.Mask.equal (x := b) (y := c) hb hc)) mem)
  let p := fun i (u v w : Fin (n i)) => u ≠ v → v ≠ w → swap u v * swap v w ∈ listGroup (l i)
  have third := bit_forall (q := fun z w => p z.1.1 z.1.2 z.2 w) ((hn.liftFin n).liftFin m) test
  have second := bit_forall (q := fun z v => ∀ w, p z.1 z.2 v w) (hn.liftFin n) third
  exact (bit_forall (q := fun i u => ∀ v w, p i u v w) hn second).congr fun _ =>
    congrArg bit (propext (alt_iff _).symm)

namespace Input

variable {q : α → Instance} {x : ∀ i, Frame history (q i)} (v : Input Γ x)
    (u : ∀ i, Finset (q i).X) (h : Cover.Shown Γ (fun i => board (q i)) u)
include v h

theorem even : Num Γ (fun i => bit ((tree (x i)).image (group (x i)) (u i) ≤
    alternatingGroup ((tree (x i)).children (u i)))) := by
  have hg := images q u h x v.budget v.generators v.forest
  have hc := children q _ u v.forest h
  apply (ForestRAM.even hg (Archive.Visible.count hc)).congr
  intro i
  let e := TreeOrder.labels (q i) (tree (x i)) (u i)
  rw [TreeOrder.images_top,← map_alt e,Subgroup.map_le_map_iff_of_injective e.permCongrHom.injective]

theorem containsAlt : Num Γ (fun i => bit (alternatingGroup ((tree (x i)).children (u i)) ≤
    (tree (x i)).image (group (x i)) (u i))) := by
  have hg := images q u h x v.budget v.generators v.forest
  have hc := children q _ u v.forest h
  apply (ForestRAM.containsAlt hg (Archive.Visible.count hc)).congr
  intro i
  let e := TreeOrder.labels (q i) (tree (x i)) (u i)
  rw [TreeOrder.images_top,← map_alt e,Subgroup.map_le_map_iff_of_injective e.permCongrHom.injective]

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
