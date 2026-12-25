module

public import GIE.Layers.Read
public import GIE.Layers.Retract

@[expose] public section

/-! # Evaluating an action presented on the supplement and the layer -/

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

open scoped Classical

abbrev topList (q : Gap) := q.family (q.pick.val+1)

def together (q : Gap) : Acting q.R q.b (max 5 q.b) where
  embedding := q.R.subtype
  faithful := q.R.subtype_injective
  gens := q.target ++ q.topList
  generated := by rw [listGroup_append,topList,family_exact]; exact q.supplement
  small := (acting q.group).small
  degree := le_max_left _ _

variable {u : α → ℕ} {a : ∀ i, (e i).R →* Perm (Fin (u i))}

abbrev Images (Γ : Context α) {e : α → Gap} {u : α → ℕ}
    (a : ∀ i, (e i).R →* Perm (Fin (u i))) :=
  PermList Γ (fun i => (acting (e i).group).gens.map (a i))

theorem image_list {G : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    {D : ∀ i, Acting (G i) (n i) (t i)} (h : Present Γ D)
    (f : ∀ i, G i →* Perm (Fin (u i))) (hu : Num Γ u)
    (s : PermList Γ (fun i => (D i).gens.map (f i))) (l : ∀ i, List (G i))
    (w : PermList Γ (fun i => (l i).map (D i).embedding)) :
    PermList Γ (fun i => (l i).map (f i)) := by
  let m i := (l i).length
  have a := mapped_entry l (fun i => (D i).embedding) w h.degree
  have c : Num Γ m := w.count.congr (fun _ => List.length_map _)
  let p : Present (Γ.bindFin m) (fun z => D z.1) :=
    ⟨h.param.liftFin m,h.degree.liftFin m,h.perms.liftFin m⟩
  have y := second_table (ρ := fun z => f z.1) p (hu.liftFin m) (s.liftFin m)
    (fun z => (l z.1).get z.2) a
  exact Atom.Probe.mapTables (l := l) (fun i => f i) c y

namespace Given

variable (h : Given Γ e)
include h

theorem together : Present Γ (fun i => (e i).together) := by
  refine ⟨((h.degree.sub (.const Γ 5)).add (.const Γ 5)).congr (fun _ => by omega),h.degree,?_⟩
  exact Word.congr (h.theta.append h.upper) fun i => by simp only [Gap.together,List.map_append,
    target_val,topList]

theorem change (hu : Num Γ u)
    (t : PermList Γ (fun i => (e i).target.map (a i)))
    (d : PermList Γ (fun i => (e i).topList.map (a i))) :
    Images (e := e) Γ a := by
  let m i := (e i).cover.generators.length
  let z (y : Pos m) := (e y.1).cover.generators.get y.2
  have f := present h.degree h.group
  have y : PermList Γ (fun i => (e i).together.gens.map (a i)) :=
    Word.congr (t.append d) fun i => by simp only [Gap.together,List.map_append]
  have c := mapped_entry (fun i => (e i).cover.generators)
    (fun i => (e i).R.subtype) h.cover.gens h.degree
  have p := second_table (D := fun y : Pos m => (e y.1).together) (ρ := fun y => a y.1)
    ((h.lift m).together) (hu.liftFin m) (y.liftFin m) z c
  exact Atom.Probe.mapTables (l := fun i => (e i).cover.generators)
    (fun i => a i) f.count p

theorem evaluate (hu : Num Γ u) (t : Images (e := e) Γ a) (g : ∀ i, (e i).R)
    (hg : Scan.Table Γ (fun i => (g i).val)) : Scan.Table Γ (fun i => a i (g i)) :=
  second_table (D := fun i => acting (e i).group) (ρ := a) (present h.degree h.group) hu t g hg

theorem mapped (hu : Num Γ u) (t : Images (e := e) Γ a)
    (l : ∀ i, List (e i).R) (b : PermList Γ (fun i => (l i).map (e i).R.subtype)) :
    PermList Γ (fun i => (l i).map (a i)) :=
  image_list (D := fun i => acting (e i).group) (present h.degree h.group) a hu t l b

theorem on_target (hu : Num Γ u) (t : Images (e := e) Γ a) :
    PermList Γ (fun i => (e i).target.map (a i)) :=
  h.mapped (a := a) hu t (fun i => (e i).target)
    (Word.congr h.theta fun i => by simp only [target_val])

theorem retract (hu : Num Γ u) (t : Images (e := e) Γ a)
    (s : ∀ i, (e i).split) (k : ∀ i, (e i).B ≤ (a i).ker) :
    Images (e := e) Γ (fun i => (e i).retract (a i) (s i) (k i)) := by
  apply h.change hu
  · apply Word.congr (h.on_target (a := a) hu t)
    intro i
    apply congrArg (Codec.permutation (u i)).list.put
    apply List.map_congr_left
    exact fun x hx => ((e i).retract_left (a i) (s i) (k i) (Subgroup.subset_closure hx)).symm
  · have c : Num Γ (fun i => (e i).topList.length) := h.upper.count.congr (fun _ => List.length_map _)
    apply Atom.Probe.mapTables _ c
    apply Word.congr (Scan.Table.identity (hu.liftFin fun i => (e i).topList.length))
    intro z
    have d : (e z.1).topList.get z.2 ∈ (e z.1).U := by
      rw [U,← family_exact]
      exact Subgroup.subset_closure (List.get_mem _ _)
    simp only [Gap.retract_right _ _ _ _ d]

end Given

end GIE.Descent.Gap
