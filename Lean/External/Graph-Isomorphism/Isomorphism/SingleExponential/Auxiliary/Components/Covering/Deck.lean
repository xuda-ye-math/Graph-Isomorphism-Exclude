module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Rows
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Crossing
public import Isomorphism.SingleExponential.Auxiliary.Components.Number

@[expose] public section

/-!
# Displaying the cover action

Retain permutation tables for the subgroup generators and ordered
representatives. To identify the image of a numbered index, compare
a translated representative with each row by subgroup membership.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM

open Formula First First.Image
open GI.Faithful (Perm)
open GI.Position.Batches First.Quartic.Inflation First.Affine.Chart
open First.Quartic.LabelScheme GI.Auxiliary.SingleExponential.Components.Covering

variable {α : Type} {Γ : Context α} {s t : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

structure Display (Γ : Context α) (π : ∀ i, G i →* Perm (s i))
    (D : ∀ i, Deck (G i)) : Prop where
  faithful : ∀ i, Function.Injective (π i)
  degree : Num Γ s
  generators : PermList Γ (fun i => (D i).gens.map (π i))
  representatives : PermList Γ (fun i => (D i).reps.map (π i))

variable {π : ∀ i, G i →* Perm (s i)} {D : ∀ i, Deck (G i)} {β : Type} {Δ : Context β}

namespace Display

variable (a : Display Γ π D)
include a

theorem weaken {e : β → α} (u : Inclusion Γ Δ e) :
    Display Δ (fun i => π (e i)) (fun i => D (e i)) :=
  ⟨fun i => a.faithful (e i),a.degree.weaken u,Word.weaken a.generators u,
    Word.weaken a.representatives u⟩

theorem liftFin (n : α → ℕ) :
    Display (Γ.bindFin n) (fun z => π z.1) (fun z => D z.1) :=
  a.weaken ⟨some,fun _ _ => rfl⟩

theorem size : Num Γ (fun i => (D i).size) :=
  (Atom.Probe.count (l := fun i => (D i).reps) (f := fun i => π i)
    a.representatives).congr fun i => (D i).size_eq.symm

theorem rep (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => π i ((D i).rep (j i))) :=
  Atom.Probe.get (l := fun i => (D i).reps) (f := fun i => π i)
    a.representatives a.degree (i := fun i => (j i).cast (D i).size_eq) hj

theorem equal (j k : ∀ i, (D i).Index) (g : ∀ i, G i)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val))
    (hg : Scan.Table Γ (fun i => π i (g i))) :
    Num Γ (fun i => bit (k i = (D i).action.act (j i) (g i))) := by
  have t := ((a.rep j hj).mul hg a.degree).mul ((a.rep k hk).inv a.degree) a.degree
  apply (PermList.member a.generators t a.degree).congr
  intro i
  rw [← map_inv,← map_mul,← map_mul,listGroup_map,(D i).generated,
    Subgroup.mem_map_iff_mem (a.faithful i),← Deck.move_iff]
  exact congrArg bit (propext eq_comm)

theorem move (j : ∀ i, (D i).Index) (g : ∀ i, G i)
    (hj : Num Γ (fun i => (j i).val)) (hg : Scan.Table Γ (fun i => π i (g i))) :
    Num Γ (fun i => ((D i).action.act (j i) (g i)).val) := by
  let n := fun i => (D i).size
  apply Components.locate a.size
  exact (a.liftFin n).equal (fun z => j z.1) Sigma.snd (fun z => g z.1)
    (hj.liftFin n) (Num.finIndex Γ n) (hg.liftFin n)

theorem action (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => π i (g i))) :
    Scan.Table Γ (fun i => (D i).action.toPerm (g i)) := by
  let n := fun i => (D i).size
  have inv : Scan.Table Γ (fun i => π i (g i)⁻¹) :=
    Word.congr (hg.inv a.degree) fun i => by simp only [map_inv]
  apply Scan.table a.size
  exact (a.liftFin n).move Sigma.snd (fun z => (g z.1)⁻¹)
    (Num.finIndex Γ n) (inv.liftFin n)

end Display

theorem build [∀ i, Finite (G i)] (π : ∀ i, G i →* Perm (s i))
    (hi : ∀ i, Function.Injective (π i)) (l : ∀ i, List (G i))
    (hl : ∀ i, listGroup (l i) = ⊤) (J : ∀ i, Subgroup (G i))
    (g : ∀ i, List (G i)) (hg : ∀ i, listGroup (g i) = J i)
    {b : α → ℕ} (hb : ∀ i, (J i).index ≤ b i) (hs : Num Γ s) (h : Num Γ b)
    (a : PermList Γ (fun i => (l i).map (π i)))
    (u : PermList Γ (fun i => (g i).map (π i))) :
    Display Γ π (fun i => Deck.build (l i) (hl i) (J i) (g i) (hg i) (b i) (hb i)) := by
  classical
  refine ⟨hi,hs,u,?_⟩
  refine Seed.stages (fun i => cosets (J i)) (fun _ => QuotientGroup.mk 1) π l hs h a
    (fun i => (bounded_iff (J i) (l i) (hl i) (b i)).mpr (hb i)) ?_
  intro β Δ e r he x y hx hy
  have d := hs.pull e r he
  apply (PermList.member (Word.pull u e r he) (hx.mul (hy.inv d) d) d).congr
  intro i
  dsimp only
  rw [← map_inv,← map_mul,listGroup_map,hg,Subgroup.mem_map_iff_mem (hi (e i)),cosets_iff]

end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM
