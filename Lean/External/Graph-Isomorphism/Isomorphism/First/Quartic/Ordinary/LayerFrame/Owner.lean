module

public import Isomorphism.First.Alternative.Promotion.Move
public import GIMachine.First.Atom.Probe.Tables
public import GIMachine.First.Labels.Transform
public import GIMachine.Graph.Rooted.Formula.Vector

@[expose] public section

/-!
# Reading owner labels and applying a coordinate restriction

The key contains the slot count, followed by the vector of owners.
A restriction is computed by scanning the points and retaining the
given permutation image exactly on the selected coordinate.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Visible

open GI.RAM GI.RAM.FrameTable GI.RAM.Formula GI.RAM.First GI.Faithful

theorem key_eq {n m : ℕ} (o : Fin n → Fin m) :
    Promotion.key o = Codec.nat.put m ++ (Codec.nat.vector n).put (fun i => (o i).val) := by
  simp only [Promotion.key,owners,Codec.vector,Codec.via,Codec.list,List.length_ofFn]
  rfl

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
    {o : ∀ i, Fin (n i) → Fin (m i)}

theorem writeKey (hn : Num Γ n) (hm : Num Γ m)
    (ho : Num (Γ.bindFin n) (fun z => (o z.1 z.2).val)) :
    Word Γ (fun i => Promotion.key (o i)) :=
  (hm.put.append (Word.vector hn (f := fun i x => (o i x).val) ho)).congr fun i =>
    (key_eq (o i)).symm

variable (hk : Word Γ (fun i => Promotion.key (o i)))

include hk

theorem slots : Num Γ m :=
  (Labels.readNat (hk.congr fun i => key_eq (o i))).1

theorem owner (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => (o i (x i)).val) := by
  have h := (Labels.readNat (hk.congr fun i => key_eq (o i))).2
  exact (h.field (hx.add (Num.const _ 1))).congr fun i => field_vector _ _

theorem clip (a : ∀ i, Fin (m i)) {p q : ∀ i, Perm (n i)}
    (h : ∀ i, Clips (o i) (a i) (p i) (q i)) (hn : Num Γ n)
    (ha : Num Γ (fun i => (a i).val)) (hp : Scan.Table Γ p) :
    Scan.Table Γ q := by
  have j := Num.finIndex Γ n
  have ho := owner (Γ := Γ.bindFin n) (n := fun z => n z.1) (m := fun z => m z.1)
    (o := fun z => o z.1) (hk.liftFin n) Sigma.snd j
  apply Scan.table hn
  apply (ho.iteEq (ha.liftFin n) ((hp.liftFin n).apply (j := Sigma.snd) j) j).congr
  intro z
  rw [h z.1 z.2]
  simp only [Fin.val_inj]
  split <;> rfl

end GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
