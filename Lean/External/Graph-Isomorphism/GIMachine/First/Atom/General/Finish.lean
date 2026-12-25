module

public import GIMachine.First.Atom.General.Advance
public import GIMachine.First.Atom.General.Paired
public import GIMachine.First.Atom.General.Driver.Relay
public import GIMachine.First.Atom.Pointwise.Domain

@[expose] public section

/-!
# Selecting and lifting at the terminal orbit partition

The selector receives the projections of the generators compressed
in the source. The paired recovery receives the original ordered
list. Compressing after projection could change both the order and
the representative, so these two lists are computed separately.
-/

noncomputable section

namespace GI.RAM.First.Atom.General

open Formula GI.Service Image

namespace Query

variable (q : Query)

def image : View := View.ofDomain q.partition.imageDomain

def project : q.v.G →* q.image.G := q.partition.action.toPerm.rangeRestrict

def projected := (q.v.D.reduce q.s).map q.project

theorem image_group (h : q.outside = none) : Nontrivial q.image.G :=
  (q.model h).nontrivial

theorem image_generated (h : q.outside = none) : listGroup q.projected = ⊤ :=
  (q.model h).generated

theorem action_eq (g : q.v.G) :
    q.image.act (q.project g) = Rename.blockAction q.partition g := by
  change (Rename.blockNumber q.partition).permCongrHom
      ((RightAction.ofPerm q.partition.action.toPerm.range.subtype).toPerm (q.project g)) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem projected_eq : q.projected.map q.image.act =
    (q.v.D.reduce q.s).map (Rename.blockAction q.partition) := by
  rw [projected,List.map_map]
  exact List.map_congr_left fun g _ => q.action_eq g

theorem full_eq : q.s.map (q.image.act.comp q.project) =
    q.s.map (Rename.blockAction q.partition) :=
  List.map_congr_left fun g _ => q.action_eq g

end Query

namespace Task

variable {C : Selector}

theorem terminal (x : Task C) (h : x.q.outside = none) :
    ∃ y : x.q.image.G, @C.accept x.q.image (x.q.image_group h)
      x.q.projected (x.q.image_generated h) x.d y ∧
      x.q.v.D.lift x.q.image.D x.q.project x.q.s y = x.z := by
  have ok := x.ok
  rw [x.q.finish h] at ok
  exact ok

variable {α : Type} {Γ : Context α} (x : α → Task C)

theorem stop (h : ∀ a, (x a).q.outside = none)
    (hn : Num Γ (fun a => (x a).q.v.n))
    (hs : PermList Γ (fun a => (x a).q.s.map (x a).q.v.act))
    (hd : Num Γ (fun a => (x a).d))
    (hm : Num Γ (fun a => Fintype.card (Quotient (x a).q.partition.r)))
    (hl : Word Γ (fun a => fields ((x a).q.v.D.points.map fun y =>
      (x a).q.partition.points.idxOf (Quotient.mk _ y)))) :
    Relay Γ (fun a => (x a).next) (fun a => response (some (x a))) := by
  let q := fun a => (x a).q
  let v := fun a => (q a).v
  let w := fun a => (q a).image
  let s := fun a => (q a).s
  let t := fun a => (q a).projected
  let P := fun a => (q a).partition
  choose y hy hz using fun a => terminal (x a) (h a)
  have hf : PermList Γ (fun a => (s a).map ((w a).act.comp (q a).project)) := by
    apply Word.congr (Rename.blocks v s P hn hs hm hl)
    exact fun a => congrArg (Codec.permutation (w a).n).list.put (q a).full_eq.symm
  have ht : PermList Γ (fun a => (t a).map (w a).act) := by
    have compressed := Pointwise.reduced v s hn hs
    apply Word.congr (Rename.blocks v (fun a => (v a).D.reduce (s a)) P hn compressed hm hl)
    exact fun a => congrArg (Codec.permutation (w a).n).list.put (q a).projected_eq.symm
  have he := @C.compute α Γ w (fun a => (q a).image_group (h a))
    t (fun a => (q a).image_generated (h a)) (fun a => (x a).d) y hy hm ht hd
  have hu := Paired.lift v w (fun a => (q a).project) s y hn hm hs hf he
  apply (Relay.stop (C := C) hu).adjust
  · intro a
    rw [next,dite_eq_left (h a)]
  exact fun a => congrArg (fun g => (Codec.permutation (v a).n).put ((v a).act g)) (hz a)

end Task

end GI.RAM.First.Atom.General
