module

public import Isomorphism.First.Enumeration.Mixed.Selection.Induced
public import Isomorphism.First.Enumeration.Mixed.Selection.Representatives

@[expose] public section

/-!
# The forest of all original orbit hierarchies
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

namespace World

variable (u : World)

abbrev points := u.B.d.points
abbrev mark := GI.Selection.tag u.ρ u.gens u.generated
abbrev origins := centers u.ρ u.gens u.generated u.B.d
abbrev top := GI.Selection.root u.ρ u.gens u.generated u.B.d
abbrev trees := forest u.ρ u.gens u.generated u.B.d u.hd u.sizes
abbrev tree (j : Fin u.origins.length) := u.bottom (u.origins.get j)

theorem trees_eq : u.trees.flatMap u.scan =
    (List.finRange u.origins.length).flatMap (fun j => (u.tree j).sites.flatMap u.scan) := by
  unfold trees forest
  rw [List.flatMap_assoc]
  rfl

theorem family_eq (h : 0 < u.B.n) : u.family.sites = u.top :: u.trees := by
  rw [family,GI.Selection.build,dite_eq_left h]
  rfl

theorem family_empty (h : ¬0 < u.B.n) : u.family.sites = [] := by
  rw [family,GI.Selection.build,dite_eq_right h]

end World

variable {α : Type} {Γ : Context α} {u : α → World}

namespace Input

variable (h : Input Γ u)
include h

theorem positions : Points Γ u (fun i => (u i).points) := by
  have m : Points Γ u (fun i => (List.finRange (u i).B.n).map (u i).B.slot) := by
    let k := fun i => (List.finRange (u i).B.n).length
    apply Archive.map (fun i => List.finRange (u i).B.n) (fun i => (u i).B.slot)
      (h.degree.congr fun _ => List.length_finRange.symm)
    apply (Num.finIndex Γ k).put.congr
    intro z
    change _ = Codec.nat.put (((u z.1).B.rank ((u z.1).B.slot
      ((List.finRange (u z.1).B.n).get z.2))).val)
    rw [World.position,List.get_eq_getElem,List.getElem_finRange]
    rfl
  exact Archive.Visible.congr m fun _ => Ordered.listing _

theorem marks {l : ∀ i, List (u i).B.X} (p : Points Γ u l) :
    Shown (Γ.bindFin (fun i => (l i).length)) (fun z => (u z.1).B)
      (fun z => (u z.1).mark ((l z.1).get z.2)) := by
  let n := fun i => (l i).length
  have y : Point (Γ.bindFin n) (u ∘ Sigma.fst)
      (fun z => (l z.1).get z.2) := p.all
  exact Input.tag (Γ := Γ.bindFin n) (u := u ∘ Sigma.fst)
    (x := fun z => (l z.1).get z.2) (h.liftFin n) y

theorem origins : Points Γ u (fun i => (u i).origins) := by
  let n := fun i => (u i).points.length
  let m := fun z : Σ i, Fin (n i) => n z.1
  have p := h.positions
  have a := h.marks p
  have b := (h.liftFin n).marks (p.liftFin n)
  change Archive.Visible Γ (fun i => (u i).key)
    (fun i => representatives (u i).mark (u i).points)
  apply Selector.reps (l := fun i => (u i).points) (v := fun i => (u i).key)
    (fun i => (u i).mark) p
  exact Shown.equal (Γ := (Γ.bindFin n).bindFin m)
    (A := fun z => (u z.1.1).B)
    (I := fun z => (u z.1.1).mark ((u z.1.1).points.get z.1.2))
    (J := fun z => (u z.1.1).mark ((u z.1.1).points.get z.2))
    (a.liftFin m) b

theorem root : Panel Γ (u := u) (fun i => (u i).top) := by
  have p := h.origins
  exact ⟨Sheet.make (A := fun i => (u i).B)
    (f := fun i j => (u i).mark ((u i).origins.get j)) p.count (h.marks p),
    fun i => centers_length (u i).ρ (u i).gens (u i).generated (u i).B.d⟩

theorem trees : Cover.Roster Γ (fun i => (u i).B) (fun i => (u i).trees.flatMap (u i).scan) := by
  let n := fun i => (u i).origins.length
  let p := fun i j => ((u i).tree j).sites.flatMap (u i).scan
  have r := h.origins
  have y : Point (Γ.bindFin n) (u ∘ Sigma.fst)
      (fun z => (u z.1).origins.get z.2) := r.all
  have g := Input.leaves (Γ := Γ.bindFin n) (u := u ∘ Sigma.fst)
    (x := fun z => (u z.1).origins.get z.2) (h.liftFin n) y
  exact Archive.Visible.congr (concat (A := fun i => (u i).B) p r.count
    (g.scan (h.liftFin n))) fun i => (u i).trees_eq.symm

theorem options : Cover.Roster Γ (fun i => (u i).B)
    (fun i => (u i).family.sites.flatMap (u i).scan) := by
  let P := fun i => 0 < (u i).B.n
  have yes : Cover.Roster (Γ.reindex (@Subtype.val α P)) (fun z => (u z.val).B)
      (fun z => (u z.val).family.sites.flatMap (u z.val).scan) := by
    have g := h.reindex (@Subtype.val α P)
    apply Archive.Visible.congr (Selector.append (g.root.candidates g) g.trees)
    intro z
    rw [(u z.val).family_eq z.property,List.flatMap_cons]
    rfl
  have no : Cover.Roster (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun z => (u z.val).B)
      (fun z => (u z.val).family.sites.flatMap (u z.val).scan) := by
    let e := @Subtype.val α (fun i => ¬ P i)
    apply Archive.Visible.congr (empty (Γ.reindex e) (fun z => (u (e z)).B))
    intro z
    rw [(u z.val).family_empty z.property,List.flatMap_nil]
  exact cases_word (leBit (Num.const Γ 1) h.degree) yes no

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
