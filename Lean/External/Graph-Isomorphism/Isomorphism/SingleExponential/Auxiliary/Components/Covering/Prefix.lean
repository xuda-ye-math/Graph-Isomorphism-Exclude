module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Search
public import GIMachine.Quartic.Solvable.Selection.Cosets
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Displaying the matching subgroup test

Check setwise stability one letter at a time. For a stable
permutation write its given images on the prefix and fixed points
off it. Use the same procedure on the computed stabilizer list.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM

open Formula First First.Image
open GI.Faithful (Perm)
open GI.Position.Batches First.Quartic.Inflation First.Affine.Chart
open First.Quartic.LabelScheme GI.Auxiliary.SingleExponential.Components.Covering

variable {α : Type} {Γ : Context α} {s t : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

private theorem same (p q : Prop) : bit p = bit q ↔ (p ↔ q) := by
  refine ⟨fun h => ?_,fun h => congrArg bit (propext h)⟩
  rw [← bit_eq p,← bit_eq q,h]

private theorem less {a b : α → ℕ} (x : Num Γ a) (y : Num Γ b) :
    Num Γ (fun i => bit (a i < b i)) := by
  apply (x.iteLt y (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

variable (π : ∀ i, G i →* Perm (s i)) (hs : Num Γ s) (ht : Num Γ t)
include hs ht

theorem stable_bit (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => π i (g i))) :
    Num Γ (fun i => bit (g i ∈ stable (π i) (t i))) := by
  let p := fun i (x : Fin (s i)) => (π i (g i) x).val < t i ↔ x.val < t i
  apply bit_forall (q := p) hs
  have a := Num.finIndex Γ s
  have b := (hg.liftFin s).apply (j := Sigma.snd) a
  exact (bit_eq_num (less b (ht.liftFin s)) (less a (ht.liftFin s))).congr fun _ =>
    congrArg bit (propext (same _ _))

theorem restrict (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => π i (g i))) :
    Scan.Table Γ (fun i => restricted (π i) (t i) (g i)) := by
  apply Scan.table hs
  have h := (stable_bit π hs ht g hg).liftFin s
  have a := Num.finIndex Γ s
  have b := (hg.liftFin s).apply (j := Sigma.snd) a
  apply (h.iteEq (Num.const _ 1) (a.iteLt (ht.liftFin s) b a) a).congr
  intro z
  by_cases e : g z.1 ∈ stable (π z.1) (t z.1)
  · simp only [bit_true e,ite_true,restricted_apply,ite_eq_left e,truncate]
    split <;> rfl
  · simp only [bit_false e,Nat.zero_ne_one,ite_false,restricted_apply,ite_eq_right e]

theorem mask_matches :
    Seed.Matches Γ (fun i => cosets (stable (π i) (t i))) (fun _ => QuotientGroup.mk 1) π := by
  intro β Δ e r hr g h hg hh
  have a := hs.pull e r hr
  have b := ht.pull e r hr
  have c : Scan.Table Δ (fun i => π (e i) (g i * (h i)⁻¹)) :=
    Word.congr (hg.mul (hh.inv a) a) fun i => by simp only [map_mul,map_inv]
  exact (stable_bit (fun i => π (e i)) a b _ c).congr fun _ =>
    congrArg bit (propext (cosets_iff _ _ _).symm)

variable [∀ i, Finite (G i)] (hb : Num Γ (fun i => 2^s i))
    (l : ∀ i, List (G i)) (hl : PermList Γ (fun i => (l i).map (π i)))
include hb hl

theorem section_list :
    PermList Γ (fun i => (sections (π i) (t i) (l i)).map (π i)) :=
  Solvable.Selection.small_word (fun i => stable (π i) (t i)) π l
    (fun i => stableTest (π i) (t i)) (fun i => stableTest_iff (π i) (t i))
    hs hb hl (fun _ => stable_index _ _) (mask_matches π hs ht)

omit hb hl [∀ i, Finite (G i)] in
theorem restrict_list (a : ∀ i, List (G i)) (h : PermList Γ (fun i => (a i).map (π i))) :
    PermList Γ (fun i => (a i).map (restricted (π i) (t i))) := by
  let n := fun i => (a i).length
  refine Atom.Probe.mapTables (n := s) (l := a) (fun i => restricted (π i) (t i))
    (Atom.Probe.count (l := a) (f := fun i => π i) h) ?_
  have k := Atom.Probe.entries (l := a) (f := fun i => π i) h hs
  have u := restrict (Γ := Γ.bindFin n) (G := fun z => G z.1) (s := fun z => s z.1)
    (t := fun z => t z.1) (fun z => π z.1) (hs.liftFin n) (ht.liftFin n)
    (fun z => (a z.1).get z.2) k
  exact u

theorem block_list : PermList Γ (fun i => blocks (π i) (t i) (l i)) :=
  restrict_list π hs ht (fun i => sections (π i) (t i) (l i)) (section_list π hs ht hb l hl)

end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM
