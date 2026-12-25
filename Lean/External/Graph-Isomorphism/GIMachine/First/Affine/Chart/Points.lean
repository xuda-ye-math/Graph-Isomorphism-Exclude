module

public import GIMachine.First.Affine.Chart.Action
public import GIMachine.First.Affine.Chart.Restrict
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Uniform point queries in the two coordinate systems

The input and output point numbers use the size of a single copy
as radix. An orbit lookup determines the output column and the
normalizing permutation needed for the remaining local lookup.
-/

namespace GI.RAM.First.Affine.Chart

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Label.Columns

structure OrbitComputer : Prop where
  reps : ∀ {α : Type} {Γ : Context α} (z : α → Job), Seeded Γ z →
    Image.Visible Γ (fun i => (z i).x) (fun i => (z i).w.reps)
  index : ∀ {α : Type} {Γ : Context α} (z : α → Job), Seeded Γ z →
    Image.Visible Γ (fun i => (z i).x) (fun i => (z i).w.reps) →
    ∀ g : ∀ i, (z i).x.P, Scan.Table Γ (fun i => (g i).val) →
      Num Γ (fun i => ((z i).index (g i)).val)

structure NumberComputer : Prop where
  action : ∀ {α : Type} {Γ : Context α} (z : α → Job), Seeded Γ z →
    Num Γ (fun i => (z i).w.order) → ∀ g : ∀ i, (z i).x.P,
    Scan.Table Γ (fun i => (g i).val) →
    ∀ hf : ∀ i, (z i).w.moved (g i) = (z i).w.T,
      Scan.Table Γ (fun i => (z i).numbered (g i) (hf i))

structure LetterComputer {a : ℕ} (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a) : Prop where
  size : ∀ {α : Type} {Γ : Context α} (z : α → Job), Seeded Γ z →
    ∀ hs : ∀ i, ¬ (z i).Small a, Num Γ (fun i => (z i).size aut (hs i))
  action : ∀ {α : Type} {Γ : Context α} (z : α → Job), Seeded Γ z →
    ∀ (hs : ∀ i, ¬ (z i).Small a) (g : ∀ i, (z i).x.P),
      Scan.Table Γ (fun i => (g i).val) →
      ∀ hf : ∀ i, (z i).w.moved (g i) = (z i).w.T,
        Scan.Table Γ (fun i => (z i).letters aut (hs i) (g i) (hf i))

variable {α : Type} {Γ : Context α} {m n : α → ℕ}

theorem coordinates (u : ∀ i, Fin (m i * n i)) (hn : Num Γ n)
    (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => (column (u i)).val) ∧ Num Γ (fun i => (point (u i)).val) := by
  have h := Atom.Prime.divide hu hn
  refine ⟨h,(hu.sub (hn.mul h)).congr ?_⟩
  intro i
  change (u i).val - n i * ((u i).val / n i) = (u i).val % n i
  have := Nat.mod_add_div (u i).val (n i)
  omega

theorem tagged (hn : Num Γ n) (j : ∀ i, Fin (m i)) (hj : Num Γ (fun i => (j i).val))
    (y : ∀ i, Fin (n i)) (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => (tag (j i) (y i)).val) :=
  hy.add (hn.mul hj)

variable (o : OrbitComputer) (z : α → Job) (h : Seeded Γ z)
    (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val))

include o h in
theorem count : Num Γ (fun i => (z i).w.reps.length) :=
  Image.Data.count (x := fun i => (z i).x) (l := fun i => (z i).w.reps) (o.reps z h)

include o h hg

theorem route (j : ∀ i, (z i).w.Index) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((z i).destination (j i) (g i)).val) ∧
    Scan.Table Γ (fun i => ((z i).normalizer (j i) (g i)).val) := by
  have hr := o.reps z h
  have at_pos (k : ∀ i, (z i).w.Index) (hk : Num Γ (fun i => (k i).val)) :
      Scan.Table Γ (fun i => ((z i).w.pos (k i)).val) :=
    h.data.toData.entry (l := fun i => (z i).w.reps) hr (i := k) hk
  have hv := (at_pos j hj).mul hg h.data.size
  have hd := o.index z h hr (fun i => (z i).w.pos (j i) * g i) hv
  exact ⟨hd,hv.mul ((at_pos (fun i => (z i).destination (j i) (g i)) hd).inv h.data.size)
    h.data.size⟩

variable {a : ℕ}

theorem small_value (b : NumberComputer) (hs : ∀ i, (z i).Small a)
    (hn : Num Γ (fun i => (z i).w.order))
    (u : ∀ i, Fin ((z i).w.reps.length * (z i).w.order)) (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => (((z i).smallColumn (hs i)).space.action.act (u i) (g i)).val) := by
  let j := fun i => column (u i)
  obtain ⟨hj,hy⟩ := coordinates u hn hu
  obtain ⟨hd,hr⟩ := route o z h g hg j hj
  have hp := b.action z h hn (fun i => (z i).normalizer (j i) (g i)) hr
    (fun i => (z i).fixed (j i) (g i))
  apply (tagged hn (fun i => (z i).destination (j i) (g i)) hd _
    (hp.apply (j := fun i => point (u i)) hy)).congr
  intro i
  exact congrArg Fin.val (((z i).small_point (hs i) (j i) (point (u i)) (g i)).symm.trans
    (congrArg (fun t => ((z i).smallColumn (hs i)).space.action.act t (g i)) (tag_point _)))

theorem large_value {aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a}
    (b : LetterComputer aut) (hs : ∀ i, ¬ (z i).Small a)
    (hn : Num Γ (fun i => (z i).size aut (hs i)))
    (u : ∀ i, Fin ((z i).w.reps.length * (z i).size aut (hs i)))
    (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => (((z i).largeColumn aut (hs i)).space.action.act (u i) (g i)).val) := by
  let j := fun i => column (u i)
  obtain ⟨hj,hy⟩ := coordinates u hn hu
  obtain ⟨hd,hr⟩ := route o z h g hg j hj
  have hp := b.action z h hs (fun i => (z i).normalizer (j i) (g i)) hr
    (fun i => (z i).fixed (j i) (g i))
  apply (tagged hn (fun i => (z i).destination (j i) (g i)) hd _
    (hp.apply (j := fun i => point (u i)) hy)).congr
  intro i
  exact congrArg Fin.val (((z i).large_point aut (hs i) (j i) (point (u i)) (g i)).symm.trans
    (congrArg (fun t => ((z i).largeColumn aut (hs i)).space.action.act t (g i)) (tag_point _)))

end GI.RAM.First.Affine.Chart
