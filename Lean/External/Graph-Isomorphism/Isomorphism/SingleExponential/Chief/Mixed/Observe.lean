module

public import Isomorphism.SingleExponential.Chief.Mixed.Root

@[expose] public section

/-!
# Reconstructing each visited row from the retained anchor numbers
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Auxiliary.SingleExponential EvaluationRAM GI.Position.Equalizer

namespace Prices

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {x : α → EvaluationRAM.Cell} {s : α → Scales}
    (p : Prices Γ x s) (r : Roster Γ x) (aux : Solver)
include p r

theorem packet (f : Feed Γ x) : Word Γ (fun i => (p.start aux i).packet) := by
  let y := fun i => (p.start aux i).x
  have g := f.generators
  have gen : Mail.Generators Γ y :=
    ⟨g.prime,g.n,g.m,g.source,g.target,g.coeffAt,g.actions⟩
  exact Mail.packet_of_generators (x := y) gen
    ⟨r.positions,r.positions.add r.points,p.masks r aux,p.parameter r,
      r.actual,fun i => (p.valid i).good⟩
    ⟨r.positions,r.points,⟨_,p.masks r aux,fun _ => le_rfl⟩,r.anchors⟩
    r.ambient ⟨r.flags.flags,r.flags.rows⟩

theorem observe (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i))
    (z : ∀ i, Vector.State.{0} (p.start aux (e i)).B.G (p.start aux (e i)).B.P
      (ZMod (p.start aux (e i)).B.p) (p.start aux (e i)).A.W)
    (hv : ∀ i, Valid aux { p.start aux (e i) with z := z i })
    (w : Word Δ (fun i => Job.packet { p.start aux (e i) with z := z i })) :
    Visible aux Δ (fun i => { p.start aux (e i) with z := z i }) := by
  let y := fun i => ({ p.start aux (e i) with z := z i } : Job)
  have d := (Mail.packet_iff (x := fun i => (y i).x)).mp w
  have hg := fun i => (hv i).good
  have power : Num Δ (fun i => 2^(y i).N.degree) :=
    (Cap.capped ((p.masks r aux).pull e k he) d.degree).congr fun i =>
      min_eq_right (Nat.pow_le_pow_right (by decide) (hg i).1)
  have exposed : EqualizerRAM.Exposed Δ (fun i => (y i).N.R) (fun i => (y i).B.v) :=
    ⟨d.degree,d.width,⟨_,power,fun _ => le_rfl⟩,d.marks⟩
  let q := fun i => (p.valid (e i)).query (y i).x.z (hg i)
  have a : Selector.Values Γ (fun i => (x i).board)
      (fun i t => ((x i).v ((x i).R.domain.anchor t)).val) := values r.anchors
  have known : Selector.Known Δ (fun i => (q i).toPath) :=
    ⟨r.positions.pull e k he,d.degree,a.pull e k he,values d.marks,(p.widths r).pull e k he⟩
  have guided : Cover.Guided Δ (fun i => (y i).x.a) := by
    refine Or.inr ⟨fun i => Option.some_ne_none _,?_⟩
    exact Selector.select (q := q) known
      ((((Num.const Γ 2).mul p.scale).add (Num.const Γ 2)).pull e k he)
      ((p.masks r aux).pull e k he) (Word.pull r.onPositions e k he)
  have vis : Prime.Visible Δ (fun i => (y i).x) :=
    ⟨d.seen (fun i => (hv i).genuine),
      ⟨⟨d.degree,d.total,power,(p.parameter r).pull e k he,d.actual,hg⟩,guided⟩,
      exposed,fun i => (hv i).order,(p.threshold r aux).pull e k he,d.ambient,d.colors⟩
  obtain ⟨c,hc,room⟩ := p.reserve
  exact ⟨hv,vis,⟨⟨_,hc.pull e k he,fun i => room (e i)⟩,known.widths⟩⟩

theorem step (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i))
    (y : β → Job) (v : ∀ i, (machine Job.packet).Visit (p.start aux (e i)) (y i))
    (w : Word Δ (fun i => (y i).packet)) : Visible aux Δ y := by
  choose z eq using fun i => same_root (v i)
  have h := funext eq
  subst y
  exact p.observe r aux e k he z
    (fun i => ((root_valid aux (p.valid (e i))).reached (v i)).1) w

theorem answer (a : Cells aux) (f : Feed Γ x) :
    Word Γ (fun i => (p.start aux i).answer) := by
  have h := p.step r aux (Δ := Γ) id id (fun _ _ => rfl) (p.start aux)
    (fun _ => Replay.Machine.Visit.root) (p.packet r aux f)
  apply solve a h (fun _ => rfl)
  intro β Δ e k he
  exact p.step r aux (Δ := Δ) e k he

end Prices

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential
