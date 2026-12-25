module

public import Isomorphism.LogSquared.LocalRAM.SweepStage
public import Isomorphism.LogSquared.LocalRAM.SweepBudget

@[expose] public section

/-! # Running exactly the turn enabled by the current stabilizer coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

variable {α : Type} {Γ : Formula.Context α} {w : α → Job}
    {i : ∀ b, Fin (w b).k} {c : ∀ b, Fin (w b).n → Bool}

namespace Known

variable (h : Known Γ w) (hi : Num Γ (fun b => (i b).val))
    (hc : Word Γ (fun b => List.ofFn (c b))) {u : α → ℕ} (hu : Num Γ u)
include h hi hc hu

theorem present (z : ∀ b, GeneratorCoset ((w b).t.S.isotropy (i b)))
    (hz : ∀ b, (w b).value (i b) (c b) (u b) = some (z b))
    (hw : Word Γ (fun b => Solvable.reply ((w b).action (i b)) (some (z b)))) :
    Plays Γ (fun b => (w b).x.log ((w b).turn (i b) (c b) (u b)))
      (fun b => Solvable.reply ((w b).action (i b))
        ((w b).x.output ((w b).turn (i b) (c b) (u b)))) := by
  let screen := fun b => (w b).screened (i b) (c b) (u b) (h.valid b) (z b) (hz b)
  let D := fun b => (w b).R.mark (i b) (c b) (u b) (z b) (screen b)
  let H := fun b => (⟨(w b).W,(w b).fee,(w b).space,(w b).packets⟩ :
    Room (w b).x (w b).a (w b).Q)
  let size := fun b => (w b).R.stage (i b) (c b) (u b) (z b) (screen b)
  obtain ⟨hl,hg⟩ := Solvable.parts (fun b => (w b).action (i b)) (fun b => some (z b))
    h.data.degree hw
  have view : Focus.Boundary Γ (fun b => (w b).t) (fun b => (w b).A) i u c z :=
    ⟨h.data,h.parts,h.action,hi,hu,hc,hl,hg⟩
  have data := view.markedData (fun b => (w b).R.bounded) h.control (fun b => (w b).link) screen
  have play := stage (x := fun b => (w b).x) (D := D) H size (fun b => (w b).pad) h.tables data
  let y := fun b => (w b).x.output ((w b).R.run (i b) (c b) (u b) (w b).fee (z b) (screen b))
  have last := play.finish (v := fun b => Solvable.reply ((w b).action (i b))
    ((w b).t.update (i b) (z b) (y b))) (by
      intro β e hy
      exact Focus.Match.translate (fun b => (w (e b)).action (i (e b)))
        (fun b => ((w (e b)).t.groupAt (i (e b)) (z (e b))).subtype)
        (fun b => (z (e b)).rep) (fun b => y (e b))
        (h.data.degree.reindex e) (hg.reindex e) hy)
  apply last.congr
  · intro b
    simp only [Port.log,events,Job.turn,hz,Route.turn,Query.requests,
      dite_eq_left (screen b),Query.requests_bind,List.append_nil]
    rfl
  intro b
  simp only [Port.output,Job.turn,hz,Route.turn,Query.run,
    dite_eq_left (screen b),Query.run_bind]
  rfl

theorem turn (hw : Word Γ (fun b => (w b).state (i b) (c b) (u b))) :
    Plays Γ (fun b => (w b).x.log ((w b).turn (i b) (c b) (u b)))
      (fun b => Solvable.reply ((w b).action (i b))
        ((w b).x.output ((w b).turn (i b) (c b) (u b)))) := by
  let v := fun b => (w b).value (i b) (c b) (u b)
  let P := fun b => v b = none
  apply Plays.cases (P := P) (Solvable.absent (fun b => (w b).action (i b)) v hw)
  · apply (Plays.done (Word.bit _ false)).congr
    · intro b
      have e : (w b.val).value (i b.val) (c b.val) (u b.val) = none := b.property
      simp only [Port.log,events,Job.turn,e,Route.turn,Query.requests,List.flatMap_nil]
    intro b
    have e : (w b.val).value (i b.val) (c b.val) (u b.val) = none := b.property
    simp only [Port.output,Job.turn,e,Route.turn,Query.run]
    rfl
  let e := @Subtype.val α (fun b => ¬P b)
  have he : ∀ b : {b // ¬P b}, ∃ y, v (e b) = some y :=
    fun b => Option.ne_none_iff_exists'.mp b.property
  choose z hz using he
  apply (h.reindex e).present (i := fun b => i (e b)) (c := fun b => c (e b))
    (hi.reindex e) (hc.reindex e) (hu.reindex e) z hz
  apply (hw.reindex e).congr
  intro b
  exact congrArg (Solvable.reply ((w (e b)).action (i (e b)))) (hz b)

end Known

end GI.LogSquared.Wide.Wire.Sweep
end
