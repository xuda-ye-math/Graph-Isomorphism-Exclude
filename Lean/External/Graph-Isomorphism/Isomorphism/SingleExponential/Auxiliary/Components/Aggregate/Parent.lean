module

public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Hierarchy
public import Isomorphism.SingleExponential.Auxiliary.Components.Orbit
public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Plan

@[expose] public section

/-!
# The local incidence count and stabilizer generators

Test equality of the selected endpoint in ambient coordinates.
Summing the answers gives the incidence count, while keeping
the corresponding transporters gives the new generator list.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Covering

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, Finite (W i)]
variable [∀ i, DecidableEq (W i)]
variable {o : ∀ i, (q i).Orbit}

omit [∀ i, Finite (W i)] [∀ i, DecidableEq (W i)] in
theorem Marked.endpoint {z : ∀ i, (q i).Address} (h : Marked Γ q z) (d : Hand) :
    Word Γ (fun i => vector (q i).ambient.2
      (label (q i).P (q i).R d (z i)).val.val) := by
  cases d
  · exact h.right
  · exact h.left

namespace Chart

variable (h : Chart Γ q o) (d : Hand) (a : ∀ i, (o i).Index)
    (ha : Num Γ (fun i => (a i).val))
include h ha

theorem sameParent (b : ∀ i, (o i).Index) (hb : Num Γ (fun i => (b i).val)) :
    Num Γ (fun i => bit (parent d (o i) (b i) = parent d (o i) (a i))) := by
  apply (Affine.Principal.equal_num ((h.point b hb).endpoint d)
    ((h.point a ha).endpoint d)).congr
  intro i
  apply congrArg bit
  rw [(vector_injective (q i).ambient.2).eq_iff]
  exact propext ⟨fun e => Subtype.ext (Subtype.ext e),
    congrArg (fun z : (vertex (q i).P (q i).R d).Center => z.val.val)⟩

theorem incidence :
    Num Γ (fun i => ((o i).K (a i)).relIndex (stabilizer d (o i) (a i))) := by
  let n := fun i => (o i).count
  have t := (h.weaken (g := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩).sameParent
    d (fun z => a z.1) (ha.liftFin n) Sigma.snd (Num.finIndex Γ n)
  apply (Num.sumFin h.rows (f := fun i j => bit
    (parent d (o i) j = parent d (o i) (a i))) t).congr
  intro i
  rw [← shared]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases e : parent d (o i) j = parent d (o i) (a i) <;> simp [bit,e]

theorem above [∀ i, Finite (G i)] :
    Num Γ (fun i => (stabilizer d (o i) (a i)).index) :=
  (Atom.Prime.divide h.rows (h.incidence d a ha)).congr fun i => index d (o i) (a i)

variable (v : Presented Γ q)
include v

omit ha in
theorem generators (j : ∀ i, (o i).Index) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => (Sift.stabilizerList (o i).action (j i) (q i).gens).map (q i).u) :=
  (Solvable.parts (fun i => (q i).u)
    (fun i => some ⟨Sift.stabilizerList (o i).action (j i) (q i).gens,
      (q i).transporter (o i) (j i) (j i)⟩) v.degree
        (v.aligned o h.rows h.action j j hj hj)).1

theorem extraLabel (j : ∀ i, (o i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (q i).u (Aggregate.step d (o i) (a i) (q i).gens (q i).top (j i))) := by
  let P := fun i => parent d (o i) (j i) = parent d (o i) (a i)
  apply cases_word (P := P) (h.sameParent d a ha j hj)
  · apply Word.congr (Word.reindex (v.movement o h.rows h.action a j ha hj).1 (@Subtype.val α P))
    intro i
    dsimp only
    rw [Aggregate.step,ite_eq_left i.property]
    rfl
  · apply Word.congr (Word.reindex (Scan.Table.identity v.degree)
      (@Subtype.val α fun i => ¬ P i))
    intro i
    dsimp only
    rw [Aggregate.step,ite_eq_right i.property,map_one]
    rfl

end Chart

end GI.RAM.Auxiliary.SingleExponential.Components
