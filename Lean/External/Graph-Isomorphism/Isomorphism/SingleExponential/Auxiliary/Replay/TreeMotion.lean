module

public import Isomorphism.SingleExponential.Auxiliary.Replay.TreeChildren
public import GIReduce.Auxiliary.SingleExponential.Replay.TreeAction
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images
public import GIMachine.First.Affine.Chart.Seed.Stages
public import GIMachine.First.Quartic.LabelScheme.Schreier

@[expose] public section

/-!
# Orbit tables for retained nodes

The visible bound of two to the degree supplies the exact number of
Schreier rounds on regions. Equality of reached images requires scanning
only the bitmaps, even when several representatives carry the same node.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.TreeWire

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open GI.RAM.QuarticProjection First.Quartic.LabelScheme First.Affine.Chart
open TreeOrder

private theorem act_mem (q : Instance) (u : Finset q.X) (g : q.G) (j : Fin q.degree) :
    j ∈ (board q).image ((motion q).act u g) ↔ action q g j ∈ (board q).image u := by
  have e : (board q).slot (action q g j) = q.π g ((board q).slot j) :=
    (board q).rank.symm_apply_apply _
  rw [Cover.Board.member,Cover.Board.member,e,motion,RightAction.ofPerm_act,
    MonoidHom.comp_apply,← map_inv (Forest.regions q.X),Forest.mem_move]
  rfl

variable {α : Type} {Γ : Context α} (p : α → Instance) (u : ∀ i, Finset (p i).X)
    (hu : Cover.Shown Γ (fun i => board (p i)) u)

include hu

theorem moved (g : ∀ i, (p i).G) (hg : Scan.Table Γ (fun i => action (p i) (g i))) :
    Cover.Shown Γ (fun i => board (p i)) (fun i => (motion (p i)).act (u i) (g i)) := by
  let n := fun i => (p i).degree
  have hs : Num Γ n := Cover.Shown.size hu
  apply Listed.Spread.encode hs
  apply SetWord.make hs
  have r := (hg.liftFin n).apply (j := Sigma.snd) (Num.finIndex Γ n)
  have m := ((Cover.Shown.slots hu).liftFin n).mem (fun z => action (p z.1) (g z.1) z.2) r
  exact m.congr fun z => congrArg bit (propext (act_mem _ _ _ _).symm)

theorem transport (g : ∀ i, (p i).G) (hg : Scan.Table Γ (fun i => action (p i) (g i))) :
    Cover.Shown Γ (fun i => board (p i))
      (fun i => Forest.regions (p i).X ((p i).π (g i)) (u i)) := by
  have hi : Scan.Table Γ (fun i => action (p i) (g i)⁻¹) :=
    Word.congr (hg.inv (Cover.Shown.size hu)) (fun _ => by simp only [map_inv])
  apply Word.congr (moved p u hu (fun i => (g i)⁻¹) hi)
  intro i
  simp only [motion,RightAction.ofPerm_act,MonoidHom.comp_apply,map_inv,inv_inv]

theorem sameImages : Seed.Matches Γ (fun i => motion (p i)) u (fun i => action (p i)) := by
  intro β Δ e k he g r hg hr
  have v : Cover.Shown Δ (fun i => board (p (e i))) (fun i => u (e i)) := hu.pull e k he
  exact Cover.Shown.equal (moved _ _ v g hg) (moved _ _ v r hr)

variable (x : ∀ i, Frame Forest.history (p i))
    (hb : Num Γ (fun i => 2 ^ (p i).degree))
    (hl : PermList Γ (fun i => (x i).l.map (action (p i))))

include hb hl

theorem representatives :
    PermList Γ (fun i => (reps (x i) (u i)).map (action (p i))) := by
  have h := hb.congr fun i => (Fintype.card_finset (α := (p i).X)).symm
  exact Seed.stages (fun i => motion (p i)) u (fun i => action (p i)) (fun i => (x i).l)
    (Cover.Shown.size hu) h hl (fun _ => Sift.orbitReps_length _ _ _) (sameImages p u hu)

theorem transports :
    PermList Γ (fun i => (TreeOrder.transports (x i) (u i)).map (action (p i))) := by
  let l := fun i => reps (x i) (u i)
  let n := fun i => (l i).length
  let f := fun i => ⇑(action (p i))
  have a := representatives p u hu x hb hl
  have hs := Cover.Shown.size hu
  have b := (Atom.Probe.entries (l := l) (f := f) a hs).inv (hs.liftFin n)
  apply Word.congr (Atom.Probe.mapTables (l := l) (fun i g => (action (p i) g)⁻¹)
    (Atom.Probe.count (l := l) (f := f) a) b)
  intro i
  simp only [TreeOrder.transports,List.map_map,Function.comp_def,map_inv,l]

theorem orbit :
    Cover.Roster Γ (fun i => board (p i)) (fun i => TreeOrder.orbit (x i) (u i)) := by
  let l := fun i => reps (x i) (u i)
  let n := fun i => (l i).length
  let f := fun i => ⇑(action (p i))
  have a := representatives p u hu x hb hl
  have e := Atom.Probe.entries (l := l) (f := f) a (Cover.Shown.size hu)
  exact Archive.map l (fun i => (motion (p i)).act (u i))
    (Atom.Probe.count (l := l) (f := f) a)
    (moved (fun z : Σ i, Fin (n i) => p z.1) (fun z => u z.1) (hu.liftFin n)
      (fun z => (l z.1).get z.2) e)

theorem generators : PermList Γ (fun i => (TreeOrder.generators (x i) (u i)).map
    ((action (p i)).comp (stabilizer (x i) (u i)).subtype)) := by
  have h := Schreier.list (ρ := fun i => motion (p i)) (x := u) (f := fun i => action (p i))
    (sameImages p u hu) (Cover.Shown.size hu) (fun i => reps (x i) (u i))
    (representatives p u hu x hb hl) (fun i => (x i).l) hl
  apply Word.congr h
  intro i
  simp only [MonoidHom.coe_comp,← List.map_map,map_generators]
  rfl

omit hu hb hl in
theorem numbered (hc : Cover.Roster Γ (fun i => board (p i))
    (fun i => TreeOrder.children (p i) (Forest.tree (x i)) (u i)))
    (g : ∀ i, stabilizer (x i) (u i))
    (hg : Scan.Table Γ (fun i => action (p i) (g i).val)) :
    Scan.Table Γ (fun i => TreeOrder.numbered (x i) (u i) (g i)) := by
  let n := fun i => (TreeOrder.children (p i) (Forest.tree (x i)) (u i)).length
  let v := fun z : Σ i, Fin (n i) => (labels (p z.1) (Forest.tree (x z.1)) (u z.1)).symm z.2
  let b := fun z : Σ i, Fin (n i) => p z.1
  have h := transport b (fun z => (v z).val) (Archive.Visible.entries hc)
    (fun z => (g z.1).val) (hg.liftFin n)
  apply Scan.table (Archive.Visible.count hc)
  exact index b (fun z => Forest.tree (x z.1)) (fun z => u z.1)
    (Archive.Visible.liftFin hc n) (fun z => observe (x z.1) (u z.1) (g z.1) (v z)) h

theorem images (ht : Word Γ (fun i => encode (p i) (Forest.tree (x i)))) :
    PermList Γ (fun i => TreeOrder.images (x i) (u i)) := by
  let l := fun i => TreeOrder.generators (x i) (u i)
  let n := fun i => (l i).length
  let f := fun i => ⇑((action (p i)).comp (stabilizer (x i) (u i)).subtype)
  have h := generators p u hu x hb hl
  have hc := children p (fun i => Forest.tree (x i)) u ht hu
  have hg := Atom.Probe.entries (l := l) (f := f) h (Cover.Shown.size hu)
  exact Atom.Probe.mapTables (l := l) (fun i => TreeOrder.numbered (x i) (u i))
    (Atom.Probe.count (l := l) (f := f) h)
    (numbered (fun z : Σ i, Fin (n i) => p z.1) (fun z => u z.1) (fun z => x z.1)
      (Archive.Visible.liftFin hc n) (fun z => (l z.1).get z.2) hg)

end GI.RAM.Auxiliary.SingleExponential.Adaptive.TreeWire
