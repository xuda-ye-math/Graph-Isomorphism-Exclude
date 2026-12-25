module

public import Isomorphism.First.Enumeration.Mixed.Roster.Wire
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Distinct local values and the words representing them
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed

open Formula Image GI.RAM.Quartic.Spectral GI.RAM.First.Quartic.LabelScheme
open EvaluationRAM.Header

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {X Y : α → Type} {k : ∀ i, X i → ℕ} {l : ∀ i, List (X i)}


open GI.Faithful

namespace FirstToken

variable {n : α → ℕ}

structure Visible (Γ : Context α) (D : ∀ i, Catalog (X i) (Y i))
    (u : ∀ i, X i → Perm (n i)) : Prop where
  degree : Num Γ n
  list : PermList Γ (fun i => (D i).words.map (u i))
  valid : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ j, X (e j), Scan.Table Δ (fun j => u (e j) (x j)) →
      Num Δ (fun j => bit (((D (e j)).token (x j)).isSome = true))
  same : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ j, X (e j), Scan.Table Δ (fun j => u (e j) (x j)) →
      ∀ y : ∀ j, X (e j), Scan.Table Δ (fun j => u (e j) (y j)) →
      Num Δ (fun j => bit ((D (e j)).token (x j) = (D (e j)).token (y j)))

namespace Visible

variable {D : ∀ i, Catalog (X i) (Y i)} {u : ∀ i, X i → Perm (n i)}
    (h : Visible Γ D u)
include h

theorem count : Num Γ (fun i => (D i).words.length) :=
  Atom.Probe.count (l := fun i => (D i).words) (f := u) h.list

theorem entries :
    Scan.Table (Γ.bindFin fun i => (D i).words.length)
      (fun b => u b.1 ((D b.1).words.get b.2)) :=
  Atom.Probe.entries (l := fun i => (D i).words) (f := u) h.list h.degree

theorem items (dec : ∀ i, DecidableEq (Y i)) (s : ∀ i, List (Y i))
    (eq : ∀ i, (D i).words.filterMap (D i).token = s i) :
    Coded Γ (fun i => (D i).key) (fun i => @List.dedup _ (dec i) (s i)) := by
  let n := fun i => (D i).words.length
  let k := fun b : Σ i, Fin (n i) => (D b.1).words.get b.2
  let m := fun b : Σ i, Fin (n i) => n b.1
  let inc := under Γ n
  have v := h.valid inc k h.entries
  have t := h.same (e := fun b : Σ a, Fin (m a) => b.1.1)
    (Δ := (Γ.bindFin n).bindFin m) ⟨some ∘ some, fun _ _ => rfl⟩
    (fun b => (D b.1.1).words.get b.2)
    (Atom.Probe.entries (l := fun b : Σ i, Fin (n i) => (D b.1).words)
      (f := fun b => u b.1) (h.list.liftFin n) (h.degree.liftFin n))
    (fun b => k b.1) (h.entries.liftFin m)
  have q := Catalog.roster D h.count v t
  let : ∀ i, DecidableEq (Y i) := dec
  apply Archive.Visible.congr (q.dedup (fun i => (D i).injective)).visible
  exact fun i => congrArg List.dedup (eq i)

theorem read (s : ∀ i, List (Y i)) (hs : Coded Γ (fun i => (D i).key) s)
    (uniq : ∀ i, (s i).Nodup) (all : ∀ i y, y ∈ s i)
    (y : ∀ i, Y i) (x : ∀ i, X i)
    (hx : Scan.Table Γ (fun i => u i (x i)))
    (ok : ∀ i, (D i).token (x i) = some (y i)) : At Γ s y := by
  let n := fun i => (D i).words.length
  have t := h.same (under Γ n) (fun b => (D b.1).words.get b.2) h.entries
    (fun b => x b.1) (hx.liftFin n)
  exact hs.find (fun i => (D i).injective) uniq
    (Catalog.value D (y := y) x ok h.count t) (fun i => all i (y i))

theorem recover (s : ∀ i, List (Y i)) (hs : Coded Γ (fun i => (D i).key) s)
    (y : ∀ i, Y i) (hy : At Γ s y) :
    Scan.Table Γ (fun i => u i ((D i).representative (y i))) :=
  Atom.Probe.get (l := fun i => (D i).words) (f := u) h.list h.degree
    (i := fun i => (D i).first (y i)) (hs.get hy)

end Visible
end FirstToken

end GI.RAM.First.Quartic.Inflation.Affine.Mixed
