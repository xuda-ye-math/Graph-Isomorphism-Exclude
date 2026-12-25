module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Orientation
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-!
# Physical permutation tables on the universal domain

Each slot consists of an ordinary assignment and an inverse coset
representative. For every source slot there is a unique destination
with the same assignment and the correct oriented ratio.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.PaintRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators.PaintOrder
open Equiv

def slotCode {X : Type} [Fintype X] [DecidableEq X] (d : Tables.Subset.Domain X)
    (s : Slot X) : Bits :=
  Replay.wrap (code d s.1) ++ (Codec.permutation _).put (table d s.2)

variable {α : Type} {Γ : Context α} {X : α → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (d : ∀ i, Tables.Subset.Domain (X i)) (hs : Num Γ (fun i => Fintype.card (X i)))
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))

theorem assignment (s : ∀ i, Slot (X i)) (h : Word Γ (fun i => slotCode (d i) (s i))) :
    Word Γ (fun i => code (d i) (s i).1) :=
  (Replay.leading h).congr fun _ => Replay.part_wrap _ _

theorem permutation (s : ∀ i, Slot (X i)) (h : Word Γ (fun i => slotCode (d i) (s i))) :
    Scan.Table Γ (fun i => table (d i) (s i).2) :=
  (Replay.suffix h).congr fun _ => Replay.rest_wrap _ _

include hs hb

theorem oneFiber (c : ∀ i, Coloring.Tests (X i)) (h : Word Γ (fun i => code (d i) (c i))) :
    Archive.Visible Γ (fun i => slotCode (d i)) (fun i => fiber (d i) (c i)) := by
  let l := fun i => (packet (d i) (c i)).tails
  let n := fun i => (l i).length
  let f := fun i => table (d i)
  have t := tails d c h hs hb
  exact Archive.map l (fun i => Prod.mk (c i))
    (Atom.Probe.count (l := l) (f := fun i => f i) t)
    ((Replay.wrapping (h.liftFin n)).append
      (Atom.Probe.entries (l := l) (f := fun i => f i) t hs))

theorem roster : Archive.Visible Γ (fun i => slotCode (d i)) (fun i => slots (d i)) := by
  let n := fun i => (tests (d i)).length
  have t := enumerate d hs hb
  exact Archive.flatMap (fun i => tests (d i)) (fun i => fiber (d i)) (Archive.Visible.count t)
    (oneFiber (Γ := Γ.bindFin n) (fun z => d z.1) (hs.liftFin n) (hb.liftFin n)
      (fun z => (tests (d z.1)).get z.2) (Archive.Visible.entries t))

theorem count : Num Γ (fun i => (slots (d i)).length) :=
  Archive.Visible.count (roster d hs hb)

variable (g : ∀ i, Perm (X i)) (hg : Scan.Table Γ (fun i => table (d i) (g i)))
include hg

omit hb in
theorem image (j k : ∀ i, Fin (slots (d i)).length)
    (hj : Word Γ (fun i => slotCode (d i) ((slots (d i)).get (j i))))
    (hk : Word Γ (fun i => slotCode (d i) ((slots (d i)).get (k i)))) :
    Num Γ (fun i => bit (action (d i) (g i) (j i) = k i)) := by
  let s := fun i => (slots (d i)).get (j i)
  let t := fun i => (slots (d i)).get (k i)
  have e := Affine.Principal.equal_num (assignment d s hj) (assignment d t hk)
  let r := fun i => (t i).2 * g i * (s i).2⁻¹
  have h : Scan.Table Γ (fun i => table (d i) (r i)) := by
    apply Word.congr (((permutation d t hk).mul hg hs).mul ((permutation d s hj).inv hs) hs)
    intro i
    simp only [r,map_mul,map_inv]
  have o := oriented d (fun i => (s i).1) (assignment d s hj) hs r h
  apply (bit_and e o).congr
  intro i
  rw [action_iff,(injective (d i)).eq_iff]

theorem atIndex (j : ∀ i, Fin (slots (d i)).length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (action (d i) (g i) (j i)).val) := by
  let n := fun i => (slots (d i)).length
  let r := roster d hs hb
  have e := image (Γ := Γ.bindFin n) (X := fun z => X z.1)
    (fun z => d z.1) (hs.liftFin n) (fun z => g z.1) (hg.liftFin n)
    (fun z => j z.1) Sigma.snd ((Archive.Visible.get r j hj).liftFin n) (Archive.Visible.entries r)
  exact firstFin (p := fun i k => action (d i) (g i) (j i) = k)
    (count d hs hb) e _ (fun _ => rfl) (fun _ _ lt he => (Nat.ne_of_lt lt) (congrArg Fin.val he.symm))

theorem move : Scan.Table Γ (fun i => action (d i) (g i)) := by
  let n := fun i => (slots (d i)).length
  apply Scan.table (count d hs hb)
  exact atIndex (Γ := Γ.bindFin n) (X := fun z => X z.1) (fun z => d z.1)
    (hs.liftFin n) (hb.liftFin n) (fun z => g z.1) (hg.liftFin n) Sigma.snd (Num.finIndex Γ n)

end GI.RAM.Auxiliary.SingleExponential.PaintRAM
