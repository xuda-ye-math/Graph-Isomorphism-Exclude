module

public import Isomorphism.LogSquared.LocalRAM.SweepProbe

@[expose] public section

/-! # Testing clipped lists and restoring a grid in its original cover -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

variable {α : Type} {Γ : Formula.Context α} {x : α → Port}
    {G Q B : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {m s k n l a : α → ℕ}
    {t : ∀ i, Linked.Input (x i).d (m i) (s i) (k i) (n i) (G i) (Q i)}
    (H : ∀ i, Room (x i) (a i) (B i)) (hw : ∀ i, (t i).width ≤ (H i).W)

variable (D : ∀ i, Linked.Input.MovingRows.Fit (t i).numbered (a i) (B i))
    {M : ∀ i, Fin (k i) → Fin (k i) → Answer (G i)}

theorem recover (tables : TablesPlay Γ x) (h : Focus.Data Γ t)
    (hs : TableLocal.Given Γ (fun i => (t i).numbered) (fun i => (D i).split))
    (encoded : Word Γ (fun i => matrix (t i) (M i))) :
    Plays Γ (fun i => (x i).log (Recover.send (x i).tables (H i).space (H i).packets (D i) (hw i) (M i) (H i).fee))
      (fun i => QuarticJoined.reply (t i).coverNumbered
        ((x i).output (Recover.send (x i).tables (H i).space (H i).packets (D i) (hw i) (M i) (H i).fee))) := by
  let L := fun i => Linked.Input.clipped (M i) (m i)
  let P := fun i => (t i).passes (L i) = true
  have hm : Word Γ (fun i => matrix (t i) (L i)) := (h.cells encoded).clipped.encoded
  apply Plays.cases (P := P) (h.passes hm)
  · let e := @Subtype.val α P
    let z := fun i : Subtype P => (t (e i)).table (L (e i)) i.property
    let size := fun i : Subtype P =>
      Recover.size (H (e i)).packets (hw (e i)) (L (e i)) i.property
    let ready := fun i : Subtype P => (H (e i)).space.fits (D (e i)) (z i) (size i)
    let y := fun i : Subtype P =>
      (x (e i)).output ((x (e i)).tables (D (e i)).split (z i) (size i) (ready i)).body
    have call := tables e (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩
      (fun i => (t (e i)).numbered) (fun i => (D (e i)).split) z size ready
      (hs.pull e id (fun _ _ => rfl))
      ((h.reindex e).packet (hm.reindex e) (fun i => i.property))
    have reply := call.finish (v := fun i => QuarticJoined.reply (t (e i)).coverNumbered
      ((t (e i)).restore (L (e i)) (y i))) (fun f hv =>
        (h.reindex (e ∘ f)).restore (hm.reindex (e ∘ f)) (fun j => y (f j)) hv)
    apply reply.congr
    · intro i
      simp only [Port.log,events,Recover.send,Query.requests,
        dite_eq_left (show (t i.val).passes (Linked.Input.clipped (M i.val) (m i.val)) = true
          from i.property),
        Query.requests_bind,List.append_nil]
      rfl
    intro i
    simp only [Port.output,Recover.send,Query.run,
        dite_eq_left (show (t i.val).passes (Linked.Input.clipped (M i.val) (m i.val)) = true
          from i.property),Query.run_bind]
    rfl
  apply (Plays.done (Word.bit _ false)).congr
  · intro i
    simp only [Port.log,events,Recover.send,Query.requests,
      dite_eq_right (show ¬(t i.val).passes (Linked.Input.clipped (M i.val) (m i.val)) = true
        from i.property),List.flatMap_nil]
  intro i
  simp only [Port.output,Recover.send,Query.run,
      dite_eq_right (show ¬(t i.val).passes (Linked.Input.clipped (M i.val) (m i.val)) = true
        from i.property)]
  rfl

end GI.LogSquared.Wide.Wire.Sweep
end
