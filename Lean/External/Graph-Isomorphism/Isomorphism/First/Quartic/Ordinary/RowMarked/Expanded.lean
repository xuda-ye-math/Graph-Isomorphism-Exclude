module

public import Isomorphism.First.Quartic.Ordinary.RowMarked.Columns
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Expanding the rows by a second label

The expanded incidence table repeats each original fiber for every
second label. The two actions use the same numbered generators.
Once the original row and the mark have been read, the expanded
index is a single mixed-radix address.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d m s k n a : α → ℕ}
    {G Q B : α → Type} [∀ b, Group (G b)] [∀ b, Group (Q b)]
    {t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b)}

variable {l : α → ℕ} {w : ∀ b, Fin (k b*l b)} {M : ∀ b, (t b).Mark (l b)}

theorem indexPair (i : ∀ b, Fin (k b)) (j : ∀ b, Fin (l b))
    (hl : Num Γ l) (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val)) :
    Num Γ (fun b => (finProdFinEquiv (i b,j b)).val) :=
  hj.add (hl.mul hi)

theorem first (hl : Num Γ l) (hw : Num Γ (fun b => (w b).val)) :
    Num Γ (fun b => (finProdFinEquiv.symm (w b)).1.val) := Atom.Prime.divide hw hl

theorem second (hl : Num Γ l) (hw : Num Γ (fun b => (w b).val)) :
    Num Γ (fun b => (finProdFinEquiv.symm (w b)).2.val) :=
  (hw.sub (hl.mul (Atom.Prime.divide hw hl))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

theorem productTable (p : ∀ b, Perm (k b)) (q : ∀ b, Perm (l b))
    (hk : Num Γ k) (hl : Num Γ l) (hp : Scan.Table Γ p) (hq : Scan.Table Γ q)
    {v : ∀ b, Perm (k b*l b)}
    (he : ∀ b j, v b j = finProdFinEquiv
      (p b (finProdFinEquiv.symm j).1,q b (finProdFinEquiv.symm j).2)) :
    Scan.Table Γ v := by
  let m := fun b => k b*l b
  have hi := Num.finIndex Γ m
  have ha := hl.liftFin m
  have hx := first (k := fun z : Σ b, Fin (m b) => k z.1) (w := Sigma.snd) ha hi
  have hy := second (k := fun z : Σ b, Fin (m b) => k z.1) (w := Sigma.snd) ha hi
  apply Scan.table (hk.mul hl)
  apply (((hq.liftFin m).apply (j := fun z => (finProdFinEquiv.symm z.2).2) hy).add
    (ha.mul ((hp.liftFin m).apply (j := fun z => (finProdFinEquiv.symm z.2).1) hx))).congr
  intro z
  rw [he]
  rfl

theorem expandedRows (h : Data Γ t) (hl : Num Γ l)
    (hM : PermList Γ (fun b => (t b).numbered.gens.map (M b).action.toPerm)) :
    PermList Γ (fun b => (t b).numbered.gens.map (M b).rows.toPerm) := by
  let r := fun b => (t b).numbered.gens
  let u := fun b => (r b).length
  let g := fun z : Σ b, Fin (u b) => (r z.1).get z.2
  apply Atom.Probe.mapTables (l := r) (fun b => (M b).rows.toPerm)
    (hM.count.congr fun _ => List.length_map _)
  apply productTable (fun z => (t z.1).S.rows.toPerm (g z))
    (fun z => (M z.1).action.toPerm (g z)) (h.rowCount.liftFin u) (hl.liftFin u)
    (Atom.Probe.entries (l := r) (f := fun b => (t b).S.rows.toPerm) h.rows h.rowCount)
    (Atom.Probe.entries (l := r) (f := fun b => (M b).action.toPerm) hM hl)
  intro z j
  rfl

theorem Data.expanded (h : Data Γ t) (hl : Num Γ l)
    (hM : PermList Γ (fun b => (t b).numbered.gens.map (M b).action.toPerm)) :
    Data Γ (fun b => (M b).expanded) := by
  refine ⟨h.parameter,h.degree,h.topDegree,h.rowCount.mul hl,h.pointCount,h.cover,h.top,
    h.numbered,expandedRows h hl hM,h.points,h.source,h.target,?_⟩
  let v := fun b => k b*l b
  let u := fun z : Σ b, Fin (v b) => n z.1
  apply square (f := fun b => (M b).expanded.incidence) (h.rowCount.mul hl) h.pointCount
  have hi := first (k := fun z : Σ b, Fin (v b) => k z.1)
    (w := Sigma.snd) (hl.liftFin v) (Num.finIndex Γ v)
  exact ((h.liftFin v).liftFin u).incidenceAt (fun z => (finProdFinEquiv.symm z.1.2).1)
    Sigma.snd (hi.liftFin u) (Num.finIndex (Γ.bindFin v) u)

end GI.RAM.Quartic.Focus

