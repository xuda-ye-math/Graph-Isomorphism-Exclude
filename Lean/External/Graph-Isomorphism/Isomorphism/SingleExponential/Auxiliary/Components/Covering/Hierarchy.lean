module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Hierarchy
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Make
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Computing the cover threshold and both stabilizer lists

The incidence count is the quotient of two displayed indices.
Branching on the resulting width changes only the subgroup chosen
for the cover. The ambient letter numbering stays fixed.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM

open Formula First First.Image
open GI.Faithful (Perm)
open GI.Position.Batches First.Quartic.Inflation First.Affine.Chart
open First.Quartic.LabelScheme GI.Auxiliary.SingleExponential.Components.Covering

variable {α : Type} {Γ : Context α} {s t : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

open GI.Auxiliary.SingleExponential.Components

theorem conditional {π : ∀ i, G i →* Perm (s i)} {D : ∀ i, Deck (G i)}
    (hi : ∀ i, Function.Injective (π i)) (hs : Num Γ s)
    (P : α → Prop) (h : Num Γ (fun i => bit (P i)))
    (u : Display (Γ.reindex (@Subtype.val α P)) (fun i => π i.val) (fun i => D i.val))
    (v : Display (Γ.reindex (@Subtype.val α fun i => ¬P i))
      (fun i => π i.val) (fun i => D i.val)) : Display Γ π D :=
  ⟨hi,hs,cases_word h u.generators v.generators,cases_word h u.representatives v.representatives⟩

variable [∀ i, Finite (G i)] (π : ∀ i, G i →* Perm (s i))
    (hi : ∀ i, Function.Injective (π i)) (C : ∀ i, Hierarchy (G i))
    {r a : α → ℕ}
    (hs : Num Γ s) (hb : Num Γ (fun i => 2^s i)) (hr : Num Γ r) (ha : Num Γ a)
    (hn : Num Γ (fun i => (C i).K.index)) (hu : Num Γ (fun i => (C i).H.index))
    (hk : PermList Γ (fun i => (C i).k.map (π i)))
    (hp : PermList Γ (fun i => (C i).p.map (π i)))
    (hg : PermList Γ (fun i => (C i).l.map (π i)))

include hn hu in
theorem incidence : Num Γ (fun i => (C i).w) := by
  apply (Atom.Prime.divide hn hu).congr
  intro i
  rw [← Subgroup.relIndex_mul_index (C i).sub,Nat.mul_div_cancel _ Subgroup.index_pos]

omit [∀ i, Finite (G i)] in
include hk in
theorem lower :
    PermList Γ (fun i => (C i).lower.map (((π i).comp (C i).H.subtype).comp
      ((C i).K.subgroupOf (C i).H).subtype)) := by
  apply Word.congr hk
  intro i
  have e : ((C i).lower.map ((C i).K.subgroupOf (C i).H).subtype).map (C i).H.subtype =
      (C i).k := by rw [Hierarchy.lower,inside_map,Hierarchy.local_map]
  refine congrArg _ ?_
  dsimp only
  conv => lhs; rw [← e,List.map_map,List.map_map]
  rfl

omit [∀ i, Finite (G i)] in
include hp in
theorem upper :
    PermList Γ (fun i => (C i).upper.map ((π i).comp (C i).H.subtype)) := by
  apply Word.congr hp
  intro i
  have e : (C i).upper.map (C i).H.subtype = (C i).p := inside_map _ _ _
  refine congrArg _ ?_
  dsimp only
  conv => lhs; rw [← e,List.map_map]
  rfl

include hs hb hr ha hn hu hk hp hg in
theorem select :
    Display Γ π (fun i => (C i).select (π i) (hi i) (r i) (a i)) := by
  let R := fun i => Aggregate.width (s i) (C i).w (r i) (a i)
  let P := fun i => R i ≤ (C i).w
  have hw := incidence C hn hu
  have hR : Num Γ R := (Atom.Prime.divide ((hb.mul hw).mul hr) ha).add (Num.const _ 1)
  have he : Num Γ (fun i => bit (P i)) := by
    apply (hR.iteLe hw (Num.const _ 1) (Num.const _ 0)).congr
    intro i
    by_cases h : R i ≤ (C i).w <;> simp [P,bit,h]
  apply conditional hi hs P he
  · let e := @Subtype.val α P
    have E : (fun i : Subtype P => (C i.val).select (π i.val) (hi i.val) (r i.val) (a i.val)) =
        fun i : Subtype P => (C i.val).crossing (π i.val) (hi i.val) (r i.val) (a i.val) i.property :=
      funext fun i => by rw [Hierarchy.select,dite_eq_left i.property]
    rw [E]
    exact display (fun i => π (e i)) (fun i => hi (e i)) (fun i => (C (e i)).K)
      (fun i => (C (e i)).H) (fun i => (C (e i)).lower) (fun _ => inside_top _ _ _)
      (fun i => (C (e i)).upper) (fun _ => inside_top _ _ _) (fun i => (C (e i)).l)
      (fun i => (C (e i)).top) (R := fun i => R (e i))
      (fun _ => Aggregate.width_pos _ _ _ _) (fun i => i.property)
      (hs.reindex e) (hb.reindex e) (hR.reindex e) ((lower π C hk).reindex e)
      ((upper π C hp).reindex e) (hg.reindex e) (hu.reindex e)
  · let e := @Subtype.val α fun i => ¬P i
    have E : (fun i : { i // ¬P i } => (C i.val).select (π i.val) (hi i.val) (r i.val) (a i.val)) =
        fun i : { i // ¬P i } => (C i.val).single := funext fun i => by rw [Hierarchy.select,dite_eq_right i.property]
    rw [E]
    exact single (fun i => π (e i)) (fun i => hi (e i)) (fun i => (C (e i)).K)
      (fun i => (C (e i)).l) (fun i => (C (e i)).top) (hs.reindex e) (hg.reindex e)
      (fun i => (C (e i)).k) (fun i => (C (e i)).low) (hk.reindex e) (hn.reindex e)

end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM
