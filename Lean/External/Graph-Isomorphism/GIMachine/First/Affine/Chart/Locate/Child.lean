module

public import GIMachine.First.Affine.Chart.Locate.Frame
public import GIMachine.First.Atom.Result

@[expose] public section

/-!
# Producing the generators of a smaller alternating model

Each restriction leaves every visible generator unchanged. In the
residual group and then in its first normal piece, the atom routine
uses the same faithful degree and returns the next generator list.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate.Frame

open Formula Image Atom GI.Service

theorem visible_base (f : Frame) : f.base.val.map f.lower.act =
    (NormalList.derived f.upper.D.ρ f.upper.D.points f.gens
      (Fintype.card f.upper.X ^ 2)).map f.upper.act := by
  unfold base GI.Tables.Fixed.Recognition.stable
  dsimp only
  exact Route.visible_full f.upper _ _ _

variable {α : Type} {Γ : Context α} (f : α → Frame)
    (h : ∀ a, (f a).Big) (hn : Num Γ (fun a => (f a).v.n))

theorem residual_list (stable : StableComputer)
    (hn : Num Γ (fun a => (f a).v.n))
    (ht : PermList Γ (fun a => (f a).t.map (f a).v.act)) :
    PermList Γ (fun a => (f a).base.val.map (f a).lower.act) := by
  have top : PermList Γ (fun a => (f a).gens.map (f a).upper.act) := by
    apply Word.congr ht
    intro a
    exact congrArg (Codec.permutation (f a).v.n).list.put
      (Route.visible_full (f a).v (f a).M (f a).t rfl).symm
  have hb := stable (fun a => (f a).upper) (fun a => (f a).gens)
    (fun _ => fullList_eq _ _ _) hn top
  apply Word.congr hb
  intro a
  exact congrArg (Codec.permutation (f a).v.n).list.put (f a).visible_base.symm

include hn

theorem middle_list (hb : PermList Γ (fun a => (f a).base.val.map (f a).lower.act)) :
    PermList Γ (fun a => ((f a).middleGens (h a)).map ((f a).middle (h a)).act) := by
  let : ∀ a, Nontrivial (f a).lower.G := fun a => (f a).nontrivial (h a)
  have hp := Atom.pieces (fun a => (f a).lower) (fun a => (f a).base.val)
    (fun a => (f a).base.property.1) hn hb
  apply Word.congr hp
  intro a
  let p := (f a).first (h a)
  exact congrArg (Codec.permutation (f a).v.n).list.put
    (Route.visible_full (f a).lower p.sub p.gens p.generated).symm

theorem child_list (stable : StableComputer)
    (ht : PermList Γ (fun a => (f a).t.map (f a).v.act)) :
    PermList Γ (fun a => ((f a).child (h a)).s.map ((f a).child (h a)).v.act) := by
  let : ∀ a, Nontrivial ((f a).middle (h a)).G :=
    fun a => ((f a).first (h a)).sub.nontrivial_iff_ne_bot.mpr ((f a).first (h a)).ne
  have hb := residual_list f stable hn ht
  have hp := middle_list f h hn hb
  have hq := Atom.pieces (fun a => (f a).middle (h a)) (fun a => (f a).middleGens (h a))
    (fun _ => fullList_eq _ _ _) hn hp
  apply Word.congr hq
  intro a
  let q := (f a).second (h a)
  exact congrArg (Codec.permutation (f a).v.n).list.put
    (Route.visible_full ((f a).middle (h a)) q.sub q.gens q.generated).symm

end GI.RAM.First.Affine.Chart.Locate.Frame
