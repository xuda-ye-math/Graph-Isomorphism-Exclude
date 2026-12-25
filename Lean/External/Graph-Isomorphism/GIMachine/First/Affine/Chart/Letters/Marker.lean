module

public import GIMachine.First.Affine.Chart.Letters.Frame
public import GIMachine.First.Affine.Chart.Locate.Result
public import GIMachine.First.Atom.General.Result

@[expose] public section

/-!
# Retrieving the prescribed marker through quotient exposure

The generic quotient routine exposes the simple quotient faithfully,
chooses the marker on that faithful action, and reverses each puncture.
The exposed natural model is a proof used by the selector. No extra
field is required on the input tape.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters

open Formula Image GI.Tables.Fixed.Recognition

def selector (hc : Locate.CandidatesComputer) : Atom.General.Selector where
  accept v _ s hs d y := ∃ hm : Locate.Natural v.G d, (locate v.D s hs hm).marker = y
  compute v _ s hs d y hy hn hg hd := by
    choose hm he using hy
    apply Word.congr (Locate.compute hc v s hs d hm hn hg hd)
    intro a
    exact congrArg (fun g => (Codec.permutation (v a).n).put ((v a).act g)) (he a)

namespace Frame

variable (F : Frame)

def view (h : F.p.domain.points = List.finRange F.s) : Atom.View where
  G := F.A
  X := Fin F.s
  eqG := F.p.eqA
  D := F.p.domain
  n := F.s
  e := Equiv.refl _
  order := (List.map_id _).trans h

def exposed :=
  letI := F.p.eqA
  letI := F.p.simple
  F.p.domain.expose F.p.gens F.p.generated F.π F.p.onto F.p.low F.p.kernel

theorem promise : Locate.Natural F.exposed.A F.d := by
  have := F.p.simple
  obtain ⟨f,_⟩ := F.exposed.simple
  obtain ⟨v,hv,hd,⟨e⟩⟩ := F.p.model
  exact ⟨v,hv,hd,⟨f.trans e⟩⟩

def chosen : F.exposed.A := (locate F.exposed.domain F.exposed.gens F.exposed.generated
  F.promise).marker

theorem lifted : F.exposed.lift F.chosen = F.p.search.hit.g := rfl

end Frame

variable {α : Type} {Γ : Context α}

theorem marker (hc : Locate.CandidatesComputer) (F : α → Frame)
    (hp : ∀ a, (F a).p.domain.points = List.finRange (F a).s)
    (hn : Num Γ (fun a => (F a).s)) (hd : Num Γ (fun a => (F a).d))
    (hg : PermList Γ (fun a => (F a).p.gens.map (F a).act))
    (hl : PermList Γ (fun a => (F a).p.low.map (F a).act)) :
    Scan.Table Γ (fun a => (F a).act (F a).p.search.hit.g) := by
  let v := fun a => (F a).view (hp a)
  let : ∀ a, Nontrivial (F a).T := fun a =>
    let := (F a).p.simple
    inferInstance
  exact Atom.General.select (selector hc) v (fun a => (F a).p.gens)
    (fun a => (F a).p.generated) (T := fun a => (F a).T)
    (fun a => (F a).π) (fun a => (F a).p.onto) (fun a => (F a).p.low)
    (fun a => (F a).p.kernel) (fun a => (F a).d) (fun a => (F a).chosen)
    (fun a => ⟨(F a).promise, rfl⟩) hn hg hl hd

theorem ready (hc : Locate.CandidatesComputer) (F : α → Frame)
    (hp : ∀ a, (F a).p.domain.points = List.finRange (F a).s)
    (he : ∀ a, (F a).hit = (F a).p.search.hit)
    (hn : Num Γ (fun a => (F a).s)) (hd : Num Γ (fun a => (F a).d))
    (hg : PermList Γ (fun a => (F a).p.gens.map (F a).act))
    (hl : PermList Γ (fun a => (F a).p.low.map (F a).act)) :
    Ready Γ F := by
  refine ⟨hn, hd, hg, hl, ?_⟩
  apply Word.congr (marker hc F hp hn hd hg hl)
  intro a
  simp only [he]

end GI.RAM.First.Affine.Chart.Letters
