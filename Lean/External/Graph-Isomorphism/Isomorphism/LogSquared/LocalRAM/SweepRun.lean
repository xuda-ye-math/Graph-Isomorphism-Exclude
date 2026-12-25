module

public import Isomorphism.LogSquared.LocalRAM.SweepTurn

@[expose] public section

/-! # Iterating the walk and collecting every ordered pair of branches -/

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
    (hc : Word Γ (fun b => List.ofFn (c b)))
include h hi hc

theorem step :
    Fold.Turn Γ (fun b => (w b).k)
      (fun b j => (w b).x.log ((w b).turn (i b) (c b) j.val))
      (fun b => (w b).state (i b) (c b)) := by
  intro β Δ e inc j hj hw
  have result := (h.pull e inc).turn (i := fun b => i (e b)) (c := fun b => c (e b))
    (hi.weaken inc) (hc.weaken inc) hj hw
  exact result.congr (fun _ => rfl) (fun b => (w (e b)).advance _ _ _)

theorem run :
    Plays Γ (fun b => (w b).x.log ((w b).R.walk (i b) (c b) (w b).fee (w b).k))
      (fun b => (w b).state (i b) (c b) (w b).k) := by
  have result := Plays.fold (u := fun b => (w b).state (i b) (c b))
    (p := fun b j => (w b).x.log ((w b).turn (i b) (c b) j.val))
    (h.initial (c := c) hi) h.data.rowCount (h.step hi hc) h.budget
    (fun b j _ => (w b).storage _ _ j)
  exact result.congr (fun b => (w b).trace _ _ _) (fun _ => rfl)

end Known

variable {α : Type} {Γ : Formula.Context α} {w : α → Job}
    {i : ∀ b, Fin (w b).k} {c : ∀ b, Fin (w b).n → Bool}

namespace Known

variable (h : Known Γ w) (hi : Num Γ (fun b => (i b).val))
include h hi

theorem branchSome (j : ∀ b, Fin (w b).k)
    (z : ∀ b, GeneratorCoset (w b).G)
    (hz : ∀ b, (w b).t.transporter (i b) (j b) = some (z b))
    (hg : Scan.Table Γ (fun b => (w b).t.cover (z b).rep)) :
    Plays Γ (fun b => (w b).x.log ((w b).R.branch (i b) (w b).fee (j b)))
      (fun b => Solvable.reply (w b).t.cover
        ((w b).x.output ((w b).R.branch (i b) (w b).fee (j b)))) := by
  let c := fun b y => (w b).t.target ((w b).t.S.points.act y (z b).rep)
  have hc := h.data.translateTarget (fun b => (w b).t.target) h.data.target
    (fun b => (z b).rep) hg
  let v := fun b => (w b).value (i b) (c b) (w b).k
  have play := h.run (i := i) (c := c) hi hc
  have last := play.finish (v := fun b => Solvable.reply (w b).t.cover
    ((w b).t.translate (i b) (z b).rep (v b))) (by
      intro β e hv
      exact Focus.Match.translate (fun b => (w (e b)).t.cover)
        (fun b => ((w (e b)).t.S.isotropy (i (e b))).subtype)
        (fun b => (z (e b)).rep) (fun b => v (e b))
        (h.data.degree.reindex e) (hg.reindex e) hv)
  apply last.congr
  · intro b
    simp only [Port.log,events,Route.branch,hz,Query.requests,
      Query.requests_bind,List.append_nil]
    rfl
  intro b
  simp only [Port.output,Route.branch,hz,Query.run,Query.run_bind]
  rfl

theorem branch (j : ∀ b, Fin (w b).k) (hj : Num Γ (fun b => (j b).val)) :
    Plays Γ (fun b => (w b).x.log ((w b).R.branch (i b) (w b).fee (j b)))
      (fun b => Solvable.reply (w b).t.cover
        ((w b).x.output ((w b).R.branch (i b) (w b).fee (j b)))) := by
  let z := fun b => (w b).t.transporter (i b) (j b)
  let P := fun b => z b = none
  have hw := h.data.transporter i j hi hj
  apply Plays.cases (P := P) (Solvable.absent (fun b => (w b).t.cover) z hw)
  · apply (Plays.done (Word.bit _ false)).congr
    · intro b
      have he : (w b.val).t.transporter (i b.val) (j b.val) = none := b.property
      simp only [Port.log,events,Route.branch,Query.requests,he,List.flatMap_nil]
    intro b
    have he : (w b.val).t.transporter (i b.val) (j b.val) = none := b.property
    simp only [Port.output,Route.branch,Query.run,he]
    rfl
  let e := @Subtype.val α (fun b => ¬P b)
  have he : ∀ b : {b // ¬P b}, ∃ y, z (e b) = some y :=
    fun b => Option.ne_none_iff_exists'.mp b.property
  choose y hy using he
  have hg := (Solvable.parts (fun b => (w b).t.cover) z h.data.degree hw).2
  apply (h.reindex e).branchSome (i := fun b => i (e b)) (hi.reindex e)
    (fun b => j (e b)) y hy
  apply Word.congr (hg.reindex e)
  intro b
  simp only [Function.comp_apply,hy,Solvable.representative,Option.map_some,Option.getD_some]

omit hi in
theorem raw :
    Plays Γ (fun b => (w b).x.log ((w b).R.grid (w b).fee))
      (fun b => matrix (w b).t ((w b).x.output ((w b).R.grid (w b).fee))) := by
  apply grid (x := fun b => (w b).x) h.data.rowCount (fun b => (w b).t.coverNumbered)
    (fun b i v => (w b).R.branch i (w b).fee v)
  intro β Δ e r he u v hu hv
  exact (h.pull e ⟨r,he⟩).branch (i := u) hu v hv

end Known

end GI.LogSquared.Wide.Wire.Sweep
end
