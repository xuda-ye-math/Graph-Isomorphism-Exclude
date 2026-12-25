module

public import Isomorphism.LogSquared.LocalRAM.SweepGrid

@[expose] public section

/-! # Computing and restoring a marked table entry -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

structure Room (x : Port) (a : ℕ) (B : Type) where
  W : ℕ
  fee : ℕ
  space : Capacity x.F x.c x.w x.u x.N a B
  packets : W^42 ≤ x.N

variable {α : Type} {Γ : Formula.Context α} {x : α → Port}
    {G Q B : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {m s k n l a : α → ℕ}
    {t : ∀ i, Linked.Input (x i).d (m i) (s i) (k i) (n i) (G i) (Q i)}
    (H : ∀ i, Room (x i) (a i) (B i)) (hw : ∀ i, (t i).width ≤ (H i).W)

variable {u : ∀ i, Fin (k i)} {D : ∀ i, (t i).Probe (u i) (a i) (B i)}
    [∀ i, DecidableEq (G i)]
    (tables : TablesPlay Γ x) (h : Focus.Probe Γ t u D)

include tables h

theorem send_some (v : ∀ i, Fin (k i)) (z : ∀ i, GeneratorCoset (G i))
    (hz : ∀ i, (t i).transporter (u i) (v i) = some (z i))
    (hg : Scan.Table Γ (fun i => (t i).cover (z i).rep)) :
    Plays Γ (fun i => (x i).log (Focused.Probe.send (x i).tables (H i).space (H i).packets (D i) (hw i) (v i) (H i).fee))
      (fun i => QuarticJoined.reply (t i).coverNumbered
        ((x i).output (Focused.Probe.send (x i).tables (H i).space (H i).packets (D i) (hw i) (v i) (H i).fee))) := by
  let g := fun i => (z i).rep
  let P := fun i => (D i).problem (g i)
  let S := fun i => ((D i).fit (g i)).split
  let size := fun i => Focused.Probe.size (H i).packets (D i) (hw i) (g i)
  let ready := fun i => (H i).space.fits ((D i).fit (g i)) (P i).table (size i)
  let y := fun i => (x i).output ((x i).tables (S i) (P i).table (size i) (ready i)).body
  let w := fun i => (P i).restore (y i)
  have known := h.problem g hg
  have call := tables id ⟨id,fun _ _ => rfl⟩ (fun i => (P i).numbered) S
    (fun i => (P i).table) size ready (h.split g) known.packet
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
    simp only [Port.log,events,Focused.Probe.send,Query.requests,hz,Query.requests_bind,
      Focused.Probe.task,List.append_nil]
    rfl
  intro i
  simp only [Port.output,Focused.Probe.send,Query.run,hz,Query.run_bind,
    Focused.Probe.task]
  rfl

theorem send (v : ∀ i, Fin (k i)) (hv : Num Γ (fun i => (v i).val)) :
    Plays Γ (fun i => (x i).log (Focused.Probe.send (x i).tables (H i).space (H i).packets (D i) (hw i) (v i) (H i).fee))
      (fun i => QuarticJoined.reply (t i).coverNumbered
        ((x i).output (Focused.Probe.send (x i).tables (H i).space (H i).packets (D i) (hw i) (v i) (H i).fee))) := by
  let z := fun i => (t i).transporter (u i) (v i)
  let P := fun i => z i = none
  have vis := h.data.transporter u v h.index hv
  apply Plays.cases (P := P) (Solvable.absent (fun i => (t i).cover) z vis)
  · apply (Plays.done (Word.bit _ false)).congr
    · intro i
      have he : (t i.val).transporter (u i.val) (v i.val) = none := i.property
      simp only [Port.log,events,Focused.Probe.send,Query.requests,he,List.flatMap_nil]
    intro i
    have he : (t i.val).transporter (u i.val) (v i.val) = none := i.property
    simp only [Port.output,Focused.Probe.send,Query.run,he]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  have he : ∀ i : {i // ¬P i}, ∃ y, z (e i) = some y :=
    fun i => Option.ne_none_iff_exists'.mp i.property
  choose y hy using he
  have hg := (Solvable.parts (fun i => (t i).cover) z h.data.degree vis).2
  apply send_some (fun i => H (e i)) (fun i => hw (e i)) (tables.pull e ⟨id,fun _ _ => rfl⟩) (h.pull e id (fun _ _ => rfl))
    (fun i => v (e i)) y hy
  apply Word.congr (hg.reindex e)
  intro i
  simp only [Function.comp_apply,hy,Solvable.representative,Option.map_some,Option.getD_some]

end GI.LogSquared.Wide.Wire.Sweep
end
