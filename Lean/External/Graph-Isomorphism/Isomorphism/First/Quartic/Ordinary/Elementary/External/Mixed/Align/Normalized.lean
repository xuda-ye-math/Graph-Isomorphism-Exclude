module

public import GIReduce.Position.Batches.PrimeSingleton
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Eligible

@[expose] public section

/-!
# The normalized choice of a correcting unit
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


namespace Batch

variable (b : Batch)

theorem fixes (g : b.eligible) (hg : g ≠ 1) :
    b.fixed g.val = some (b.E.coeff g) := by
  let m : b.M := ⟨g.val,g.property.1⟩
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp
    ((b.x.N.D.stabilizes_iff b.x.B.e b.x.N.a b.x.b b.rs b.spans m).mpr g.property)
  change b.fixed g.val = some u at hu
  let _ := b.x.N.A.ambientEq
  change b.fixed g.val = some (if g = 1 then 1 else
    (b.x.N.D.primeCorrection b.x.B.e b.x.N.a b.x.b b.rs b.rs g.val).getD 1)
  rw [ite_eq_right hg,GI.Position.Batches.Context.primeCorrection_one]
  change b.fixed g.val = some ((b.fixed g.val).getD 1)
  rw [hu]
  rfl

theorem faithful : Function.Injective b.perm :=
  (EqualizerRAM.ambient_faithful b.x.N.R b.x.B.v).comp b.eligible.subtype_injective

theorem one (g : b.eligible) : Scan.distance (b.perm g) 1 = 0 ↔ g = 1 := by
  rw [Scan.distance_eq,← map_one b.perm,b.faithful.eq_iff]

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h


theorem identity (g : ∀ i, (b i).eligible)
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Num Γ (fun i => bit (g i = 1)) := by
  have hn := h.visible.total
  have p := bit_isZero (hg.distance_num (Scan.Table.identity hn) hn)
  exact p.congr fun i => congrArg bit (propext ((b i).one (g i)))

variable (op : UnitRAM.Serves) (hf : ∀ i, Span.Faithful (b i).x)
include op hf

theorem normalized (g : ∀ i, (b i).eligible)
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Word Γ (fun i => Span.scalar (b i).x (Span.value (b i).x ((b i).E.coeff (g i)))) := by
  apply cases_word (h.identity g hg)
  · have one := (Span.exposed h.visible.seen hf).one
    apply (one.reindex Subtype.val).congr
    intro i
    rw [i.property]
    exact congrArg (fun c => Span.scalar (b i.val).x (Span.value (b i.val).x c))
      (b i.val).E.identity.symm
  · let e := @Subtype.val α (fun i => g i ≠ 1)
    have w := h.fixed op hf (fun i => (g i).val) hg
    exact Span.strip (x := fun i => (b (e i)).x)
      (s := fun i => (b (e i)).fixed (g (e i)).val) (w.reindex e)
      (fun i => (b (e i)).E.coeff (g (e i))) (fun i => (b (e i)).fixes _ i.property)

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

