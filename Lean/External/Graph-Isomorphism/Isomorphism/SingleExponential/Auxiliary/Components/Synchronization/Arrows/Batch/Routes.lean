module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.Routes
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.BridgeDerived
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Cells

@[expose] public section

/-!
# Reading the padded branch movements
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RouteRAM

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Routes

variable {α : Type} {Γ : Context α} {s : α → ℕ} {G : α → Type}
    [∀ i, Group (G i)] {u : ∀ i, G i →* Perm (s i)}
    {D : ∀ i, Deck (G i)} (h : CoverRAM.Display Γ u D)
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val))

include h hj

theorem baseWord :
    PermList Γ (fun i => (base (D i) (j i)).map (label (D i) (u i) (j i))) := by
  apply Word.congr (h.atRow j hj)
  intro i
  dsimp only
  rw [← base_map (D i) (j i), List.map_map]
  rfl

variable [∀ i, DecidableEq (G i)]

theorem gensWord :
    PermList Γ (fun i => (gens (D i) (u i) (h.faithful i) (j i)).map
      ((u i).comp (N (D i) (j i)).subtype)) := by
  have hg := Derived.gensWord (fun i => label (D i) (u i) (j i))
    (fun i => faithful (D i) (u i) (h.faithful i) (j i))
    (fun i => base (D i) (j i)) h.degree (baseWord h j hj)
  apply Word.congr hg
  intro i
  have eq := congrArg (List.map (u i)) (gens_map (D i) (u i) (h.faithful i) (j i))
  rw [List.map_map, raw, List.map_map] at eq
  exact congrArg (Codec.permutation _).list.put eq.symm

variable (hb : Num Γ (fun i => 2 ^ s i)) (z : ∀ i, Slot (s i))
    (hz : Num Γ (fun i => (z i).val))

include hb hz

theorem pickWord : Scan.Table Γ (fun i => u i (pick (D i) (j i) (z i)).val) := by
  let : ∀ i, Finite (G i) := fun i => Finite.of_injective _ (h.faithful i)
  let l := fun i => reps (D i) (j i) (s i)
  let p := fun i => label (D i) (u i) (j i)
  have hrep : PermList Γ (fun i => (l i).map (p i)) :=
    Derived.repsWord p (fun i => faithful (D i) (u i) (h.faithful i) (j i))
      (fun i => base (D i) (j i)) (fun i => top (D i) (j i)) h.degree hb (baseWord h j hj)
  have len := Atom.Probe.count (l := l) (f := fun i => p i) hrep
  let P := fun i => (z i).val < (l i).length
  have test : Num Γ (fun i => bit (P i)) :=
    (hz.iteLt len (Num.const _ 1) (Num.const _ 0)).congr fun i => by
      by_cases hi : (z i).val < (l i).length <;> simp [P, bit, hi]
  apply cases_word test
  · let e := @Subtype.val α P
    have t := Atom.Probe.get (l := fun i => l (e i)) (f := fun i => p (e i))
      (Word.reindex hrep e) (h.degree.reindex e)
      (i := fun i => ⟨(z (e i)).val, i.property⟩) (hz.reindex e)
    apply Word.congr t
    intro i
    dsimp only [e]
    rw [pick, dite_eq_left i.property]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  apply Word.congr (Scan.Table.identity (h.degree.reindex e))
  intro i
  dsimp only [e]
  rw [pick, dite_eq_right i.property, Subgroup.coe_one, map_one]
  rfl

theorem offsetWord (k : ∀ i, (D i).Index) (hk : Num Γ (fun i => (k i).val)) :
    Scan.Table Γ (fun i => u i (offset (D i) (j i) (k i) (z i))) :=
  Word.congr ((pickWord h j hj hb z hz).mul (h.through j hj k hk) h.degree) fun i => by
    simp only [offset, through, map_mul]

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RouteRAM
