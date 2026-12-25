module

public import Isomorphism.First.Quartic.Ordinary.RowFocus.Port

@[expose] public section

/-!
# Sending a probe for a fixed pair of rows

A missing transporter requires no dialogue. With a transporter,
the two images on its source-row stabilizer supply the split. The
table result is pulled back there before the representative is
translated to the covering group.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Port r}
    {G Q B : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {m s k n l a : α → ℕ}
    {t : ∀ i, Linked.Input (x i).d (m i) (s i) (k i) (n i) (G i) (Q i)}
    {p : α → GI.Bound.Monomial}

variable {u : ∀ i, Fin (k i)} {D : ∀ i, (t i).Probe (u i) (a i) (B i)}
    [∀ i, DecidableEq (G i)]
    (H : ∀ i, Linked.Input.MovingRows.Ready (t i) (x i).F (x i).c r (p i) (a i) (B i))
    (tables : TablesAt Γ x) (h : Focus.Probe Γ t u D)

include tables h

theorem send_some (v : ∀ i, Fin (k i)) (z : ∀ i, GeneratorCoset (G i))
    (hz : ∀ i, (t i).transporter (u i) (v i) = some (z i))
    (hg : Scan.Table Γ (fun i => (t i).cover (z i).rep)) :
    Plays Γ (fun i => (x i).log ((D i).send (x i).T (H i) (v i)))
      (fun i => QuarticJoined.reply (t i).coverNumbered
        ((x i).output ((D i).send (x i).T (H i) (v i)))) := by
  let g := fun i => (z i).rep
  let P := fun i => (D i).problem (g i)
  let S := fun i => ((D i).fit (g i)).split
  let ready := fun i => (D i).local_limits (H i) (g i)
  let y := fun i => (x i).output (Table.Local.run (x i).T (ready i))
  let w := fun i => (P i).restore (y i)
  have known := h.problem g hg
  have call := TablesAt.apply tables (fun i => (P i).numbered) S
    (fun i => (P i).table) ready (h.split g) known.packet
  have reply := call.finish (v := fun i => QuarticJoined.reply (t i).coverNumbered
      ((t i).translate (u i) (g i) (w i))) (by
    intro β f hv
    have restore := (known.pull (Δ := Γ.reindex f) f id (fun _ _ => rfl)).restore
      (fun b => y (f b)) hv
    exact Focus.Match.translate (fun b => (t (f b)).cover)
      (fun b => ((t (f b)).S.isotropy (u (f b))).subtype)
      (fun b => g (f b)) (fun b => w (f b)) (h.data.degree.reindex f)
      (hg.reindex f) restore)
  apply reply.congr
  · intro i
    simp only [Port.log,Linked.Input.Probe.send,Query.requests,hz,Query.requests_bind,
      Matching.Problem.runLocal,List.append_nil]
  intro i
  simp only [Port.output,Linked.Input.Probe.send,Query.run,hz,Query.run_bind,
    Matching.Problem.runLocal]
  rfl

theorem send (v : ∀ i, Fin (k i)) (hv : Num Γ (fun i => (v i).val)) :
    Plays Γ (fun i => (x i).log ((D i).send (x i).T (H i) (v i)))
      (fun i => QuarticJoined.reply (t i).coverNumbered
        ((x i).output ((D i).send (x i).T (H i) (v i)))) := by
  let z := fun i => (t i).transporter (u i) (v i)
  let P := fun i => z i = none
  have hw := h.data.transporter u v h.index hv
  apply Plays.cases (P := P) (Solvable.absent (fun i => (t i).cover) z hw)
  · apply (Plays.done (Word.bit _ false)).congr
    · intro i
      have he : (t i.val).transporter (u i.val) (v i.val) = none := i.property
      simp only [Port.log,Linked.Input.Probe.send,Query.requests,he,List.map_nil]
    intro i
    have he : (t i.val).transporter (u i.val) (v i.val) = none := i.property
    simp only [Port.output,Linked.Input.Probe.send,Query.run,he]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  have he : ∀ i : {i // ¬P i}, ∃ y, z (e i) = some y :=
    fun i => Option.ne_none_iff_exists'.mp i.property
  choose y hy using he
  have hg := (Solvable.parts (fun i => (t i).cover) z h.data.degree hw).2
  apply send_some (fun i => H (e i)) (tables.reindex e) (h.pull e id (fun _ _ => rfl))
    (fun i => v (e i)) y hy
  apply Word.congr (hg.reindex e)
  intro i
  simp only [Function.comp_apply,hy,Solvable.representative,Option.map_some,Option.getD_some]

end GI.Quartic.OrdinaryRAM.Regular.RowFocus

