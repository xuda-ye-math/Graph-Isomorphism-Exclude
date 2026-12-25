module

public import GIE.Layers.Choose
public import Isomorphism.LogSquared.QuotientRAM.Orbit
public import Isomorphism.LogSquared.QuotientRAM.Elementary

@[expose] public section

/-! # Computing the first supplemented section from the two generator lists -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}

theorem cover_gens (q : Gap) : q.cover.generators.map q.cover.group.subtype = q.group := by
  simp [cover,asMembers,Function.comp_def]
  change q.group.attach.map Subtype.val = _
  simp

theorem found_iff (q : Gap) (i : Fin q.span) :
    q.found i ↔ q.R ≤ listGroup (q.theta ++ (q.family (i.val+1)).map q.R.subtype) := by
  rw [listGroup_append,listGroup_map,family_exact,← P_map,← Subgroup.map_sup]
  have a := Subgroup.map_le_map_iff_of_injective (H := (⊤ : Subgroup q.R))
    (K := q.P ⊔ q.term (i.val+1)) q.R.subtype_injective
  rw [top_map] at a
  exact (show q.P ⊔ q.term (i.val+1) = ⊤ ↔ _ from eq_top_iff).trans a.symm

structure Given (Γ : Context α) (e : α → Gap) : Prop where
  degree : Num Γ (fun i => (e i).b)
  theta : PermList Γ (fun i => (e i).theta)
  group : PermList Γ (fun i => (e i).group)

theorem read (h : Word Γ (fun i => (e i).input)) : Given Γ e := by
  obtain ⟨d,w⟩ := readNat h
  obtain ⟨l,r⟩ := readPair w
  exact ⟨d,l,r⟩

namespace Given

variable (w : Given Γ e)
include w

theorem write : Word Γ (fun i => (e i).input) :=
  w.degree.put.append (writePair w.theta w.group)

theorem cover : Explicit.Wire.Given Γ (fun i => (e i).cover) :=
  ⟨w.degree,Word.congr w.group fun i => by simp only [cover_gens],PermList.empty _⟩

theorem lift (n : α → ℕ) : Given (Γ.bindFin n) (fun y => e y.1) :=
  ⟨w.degree.liftFin n,w.theta.liftFin n,w.group.liftFin n⟩

theorem list {i : α → ℕ} (h : Num Γ i) :
    PermList Γ (fun a => ((e a).family (i a)).map (e a).R.subtype) :=
  QuotientChief.visible w.cover i h

theorem selected : Num Γ (fun i => (e i).pick.val) := by
  let m i := (e i).span
  apply first_num (fun i => (e i).possible) (QuotientChief.count w.cover)
  have a := w.lift m
  have l := a.list ((Num.finIndex Γ m).add (.const _ 1))
  exact Truth.iff (a.group.included (a.theta.append l) a.degree) (fun z =>
    ((e z.1).found_iff z.2).symm)

theorem comm_bit : Truth Γ (fun i => (e i).comm) :=
  Dispatch.flag w.cover (fun i => (e i).pick) w.selected

theorem low : Explicit.Wire.Given Γ (fun i => (e i).low) :=
  ⟨w.degree,w.cover.gens,w.list w.selected⟩

theorem upper : PermList Γ (fun i => ((e i).family ((e i).pick.val+1)).map (e i).R.subtype) :=
  w.list (w.selected.add (.const _ 1))

theorem packet : Word Γ (fun i => Dispatch.packet (e i).cover (e i).pick.val) :=
  w.degree.put.append (Word.append w.cover.gens (Word.append w.low.relations w.upper))

end Given

end GIE.Descent.Gap
