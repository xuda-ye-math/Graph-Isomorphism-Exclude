module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Point

@[expose] public section

/-!
# Converting point coordinates to and from the domain order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

private theorem indexEq {G : Type} [DecidableEq G] (l : List G) {a b : G}
    (ha : a ∈ l) (hb : b ∈ l) (h : l.idxOf a = l.idxOf b) : a = b := by
  have eq : (⟨l.idxOf a,List.idxOf_lt_length_of_mem ha⟩ : Fin l.length) =
      ⟨l.idxOf b,List.idxOf_lt_length_of_mem hb⟩ := Fin.ext h
  exact (List.idxOf_get (List.idxOf_lt_length_of_mem ha)).symm.trans
    ((congrArg l.get eq).trans (List.idxOf_get (List.idxOf_lt_length_of_mem hb)))

theorem same (z : Cell) (a b : z.Y.Point) :
    a.val.1 = b.val.1 ∧ row z a = row z b ↔ a = b := by
  refine ⟨fun h => ?_,by rintro rfl;exact ⟨rfl,rfl⟩⟩
  have e := h.1
  have eq : values z a.val.1 = values z b.val.1 := congrArg (values z) e
  have h₂ := h.2
  unfold row at h₂
  rw [eq] at h₂
  exact Subtype.ext (Prod.ext e (indexEq _ (eq ▸ mem z a) (mem z b) h₂))

theorem compare {a b : ∀ i, (x i).Y.Point} (ha : Known Γ x a) (hb : Known Γ x b) :
    Num Γ (fun i => bit (a i = b i)) := by
  obtain ⟨a₁,a₂⟩ := unpack (p := a) ha
  obtain ⟨b₁,b₂⟩ := unpack (p := b) hb
  apply (bit_and (sameSite (x := x) a₁ b₁)
    (equal ((entry (p := a)).mp a₂) ((entry (p := b)).mp b₂))).congr
  intro i
  rw [same]

theorem Access.atPoint (h : Access Γ x) (j : ∀ i, Fin (x i).points)
    (hj : Num Γ (fun i => (j i).val)) :
    Known Γ x (fun i => (x i).v.symm (j i)) :=
  @Archive.Visible.get α Γ (fun i => (x i).Y.Point) (fun i => code (x i))
    (fun i => (x i).R.domain.points) h.sheet j hj

theorem Access.allPoints (h : Access Γ x) :
    Known (Γ.bindFin fun i => (x i).points) (fun z => x z.1)
      (fun z => (x z.1).v.symm z.2) :=
  @Archive.Visible.entries α Γ (fun i => (x i).Y.Point) (fun i => code (x i))
    (fun i => (x i).R.domain.points) h.sheet

theorem Access.address (h : Access Γ x) (p : ∀ i, (x i).Y.Point)
    (hp : Known Γ x p) : Num Γ (fun i => ((x i).v (p i)).val) := by
  refine firstFin (p := fun i j => (x i).v.symm j = p i) h.points ?_
    (fun i => (x i).v (p i)) (fun i => (x i).v.symm_apply_apply _) ?_
  · exact compare (α := Σ i, Fin (x i).points) (Γ := Γ.bindFin fun i => (x i).points)
      (x := fun z => x z.1) (a := fun z => (x z.1).v.symm z.2)
      (b := fun z => p z.1) h.allPoints (Word.liftFin hp (fun i => (x i).points))
  intro i j hj he
  have eq := (x i).v.apply_symm_apply j
  rw [he] at eq
  rw [eq] at hj
  exact Nat.lt_irrefl _ hj

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
