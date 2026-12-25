module

public import Isomorphism.First.Quartic.Ordinary.RowWalk.Run

@[expose] public section

/-!
# Choosing a root image and translating back to the cover

A row transporter gives the target used during all turns. After
the last turn its representative is multiplied on the right.
Failure to find a transporter gives a negative cell immediately.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers


namespace Walk

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {w : α → Job r}
    {i : ∀ b, Fin (w b).k} {c : ∀ b, Fin (w b).n → Bool}

namespace Known

variable (h : Known Γ w) (hi : Num Γ (fun b => (i b).val))
include h hi

theorem branchSome (j : ∀ b, Fin (w b).k)
    (z : ∀ b, GeneratorCoset (w b).G)
    (hz : ∀ b, (w b).t.transporter (i b) (j b) = some (z b))
    (hg : Scan.Table Γ (fun b => (w b).t.cover (z b).rep)) :
    Plays Γ (fun b => (w b).x.log ((w b).R.callBranch (i b) (j b)))
      (fun b => Solvable.reply (w b).t.cover
        ((w b).x.output ((w b).R.callBranch (i b) (j b)))) := by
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
    simp only [Port.log,Linked.Input.Turns.callBranch,hz,Query.requests,
      Query.requests_bind,List.append_nil]
    rfl
  intro b
  simp only [Port.output,Linked.Input.Turns.callBranch,hz,Query.run,Query.run_bind]
  rfl

theorem branch (j : ∀ b, Fin (w b).k) (hj : Num Γ (fun b => (j b).val)) :
    Plays Γ (fun b => (w b).x.log ((w b).R.callBranch (i b) (j b)))
      (fun b => Solvable.reply (w b).t.cover
        ((w b).x.output ((w b).R.callBranch (i b) (j b)))) := by
  let z := fun b => (w b).t.transporter (i b) (j b)
  let P := fun b => z b = none
  have hw := h.data.transporter i j hi hj
  apply Plays.cases (P := P) (Solvable.absent (fun b => (w b).t.cover) z hw)
  · apply (Plays.done (Word.bit _ false)).congr
    · intro b
      have he : (w b.val).t.transporter (i b.val) (j b.val) = none := b.property
      simp only [Port.log,Linked.Input.Turns.callBranch,Query.requests,he,List.map_nil]
    intro b
    have he : (w b.val).t.transporter (i b.val) (j b.val) = none := b.property
    simp only [Port.output,Linked.Input.Turns.callBranch,Query.run,he]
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
    Plays Γ (fun b => (w b).x.log (w b).R.matrixQuery)
      (fun b => matrix (w b).t ((w b).x.output (w b).R.matrixQuery)) := by
  apply Plays.gather (j := fun b => (w b).x.j) (F := fun b => (w b).x.F)
    (c := fun b => (w b).x.c) h.data.rowCount (fun b => (w b).t.coverNumbered)
    (fun b => (w b).R.callBranch) (fun b => (w b).x.f) (fun b => (w b).x.io)
  intro β Δ e r he u v hu hv
  exact (h.pull e ⟨r,he⟩).branch (i := u) hu v hv

end Known
end Walk
end GI.Quartic.OrdinaryRAM.Regular.RowFocus

