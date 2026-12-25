module

public import GIMachine.First.Direct.Mask.Search
public import GIMachine.First.Direct.Mask.Single
public import GIMachine.First.Direct.Row
public import GIMachine.First.Direct.Extension.Row

@[expose] public section

/-!
# Testing simultaneous three-cycle tables

Each entry retains its lift in the ambient permutation group and its
natural image on letters. The orbit representative moves the first
factor into the requested coordinate. The resulting row action tests
the single-coordinate stabilizer.
-/

noncomputable section

namespace GI.RAM.First.Direct.Mask

open Formula Image
open GI.Tables GI.Tables.Fixed.Joint GI.Tables.Label GI.Tables.Label.Decode

variable {α : Type} {Γ : Context α}

theorem nested {β : Type} {Δ : Context β} {m n : α → ℕ}
    {t : ∀ z : Σ i, Fin (m i), Faithful.Perm (n z.1)}
    {e : β → α} (ι : Inclusion Γ Δ e) (ht : Scan.Table (Γ.bindFin m) t) :
    Scan.Table (Δ.bindFin fun b => m (e b)) (fun z => t ⟨e z.1, z.2⟩) := by
  refine Word.pull (Δ := Δ.bindFin fun b => m (e b)) ht
    (fun z => ⟨e z.1, z.2⟩) (Option.map ι.port) ?_
  rintro (_ | j) z
  · rfl
  · exact ι.value j z.1

variable {d s : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    (u : ∀ i, Section (d i) (s i) (H i)) (w : ∀ i, (u i).Seed)
    (h : Given Γ u) (hs : Seeded Γ u w)

include h hs

theorem fixes_num (k : ∀ i, (w i).Index) (hk : Num Γ (fun i => (k i).val))
    (g : ∀ i, (w i).K)
    (hg : Scan.Table Γ (fun i => (u i).base.action (g i).val.val)) :
    Num Γ (fun i => bit ((u i).source.toPerm
      ((u i).move ((w i).pos (k i)) (g i).val).val (u i).row = (u i).row)) := by
  have rep := Atom.Probe.get (l := fun i => (w i).reps) (f := fun i => (u i).base.action)
    hs.reps h.size (i := k) hk
  let move := fun i => ((u i).move ((w i).pos (k i)) (g i).val).val
  have table : Scan.Table Γ (fun i => (u i).base.action (move i)) := by
    apply Word.congr (((rep.inv h.size).mul hg h.size).mul rep h.size)
    intro i
    dsimp only [move, Section.move]
    rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv, inv_inv]
  have act := rowAction u h move table
  exact equal (x := fun i => (u i).source.toPerm (move i) (u i).row)
    (y := fun i => (u i).row) (act.apply (j := fun i => (u i).row) (row h)) (row h)

theorem triple_num {v : α → ℕ} (hv : ∀ i, 7 ≤ v i) (j : ∀ i, (w i).T ≃* Alt (v i))
    (l : ∀ i, List (w i).K)
    (cover : ∀ i, ∀ t : (w i).T, (j i t).val.IsThreeCycle →
      t ∈ (l i).map ((u i).project.subgroupMap (w i).K))
    (hn : Num Γ v) (hc : Num Γ (fun i => (l i).length))
    (hl : Scan.Table (Γ.bindFin fun i => (l i).length)
      (fun z => (u z.1).base.action ((l z.1).get z.2).val.val))
    (ht : Scan.Table (Γ.bindFin fun i => (l i).length)
      (fun z => (j z.1 ((u z.1).project.subgroupMap (w z.1).K ((l z.1).get z.2))).val))
    (k : ∀ i, (w i).Index) (x y z : ∀ i, Fin (v i))
    (hk : Num Γ (fun i => (k i).val)) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) (hz : Num Γ (fun i => (z i).val)) :
    Num Γ (fun i => bit (Simple.Support.triple
      (Marks.piece ((u i).M ((w i).letters (hv i) (j i)).coordinates) (k i))
      (x i) (y i) (z i))) := by
  let m := fun i => (l i).length
  let t := fun i (r : Fin (m i)) =>
    (j i ((u i).project.subgroupMap (w i).K ((l i).get r))).val
  let fixed := fun i (r : Fin (m i)) => (u i).source.toPerm
    ((u i).move ((w i).pos (k i)) ((l i).get r).val).val (u i).row = (u i).row
  have ok := fixes_num (Γ := Γ.bindFin m) (d := fun z => d z.1)
    (s := fun z => s z.1) (H := fun z => H z.1)
    (fun z => u z.1) (fun z => w z.1) (h.liftFin m) (hs.liftFin m)
    (fun z => k z.1) (hk.liftFin m) (fun z => (l z.1).get z.2) hl
  have found := search hn hc t fixed ht ok x y z hx hy hz
  exact found.congr fun i => congrArg bit (propext
    (triple_iff (w i) (hv i) (j i) (k i) (l i) (cover i) (x i) (y i) (z i)).symm)

end GI.RAM.First.Direct.Mask
