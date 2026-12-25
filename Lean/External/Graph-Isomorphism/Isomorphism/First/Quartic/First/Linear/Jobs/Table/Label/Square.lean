module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Transport
public import GIMachine.First.Restrict.Assemble

@[expose] public section

/-!
# Initial names and the square input rectangle

The row stabilizer is found from the row-to-itself transporter. The
cell reader is applied in row-major order under two bound variables.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Tables.Label.Orbit
open GI.RAM.First.Quartic.Restriction (rect matrix_rows)

namespace Rows

theorem self {H : Type} [Group H] {d s n : ℕ} (R : Numbered d s H)
    (τ : RightAction H (Fin n)) (i : Fin n) :
    transporter R τ i i = some ⟨Sift.stabilizerList τ i R.gens,label τ R.gens i i⟩ := by
  unfold transporter label
  cases h : (Sift.orbitReps τ i R.gens).find? (fun g => decide (τ.act i g = i)) with
  | some g => rfl
  | none =>
    obtain ⟨g,hg,he⟩ := Sift.orbitReps_complete τ i R.gens (Subgroup.one_mem (listGroup R.gens))
    exact False.elim (List.find?_eq_none.mp h g hg (decide_eq_true (he.trans (τ.act_one _))))

end Rows

variable {α β : Type} {Γ : Context α} {p : α → Problem}
    (h : Known Γ p)

include h

theorem Known.actors :
    PermList Γ (fun i => (stabilizer (p i).S (p i).τ (p i).i).gens.map (p i).base.action) := by
  let R := fun i => (p i).base
  let g := fun i => Sift.stabilizerList (p i).τ (p i).i (R i).gens
  let w := fun i => label (p i).τ (R i).gens (p i).i (p i).i
  have t := Rows.transport R (fun i => (p i).τ) (fun i => (p i).i) (fun i => (p i).i)
    h.size h.k h.motion h.start h.start
  have c : Word Γ (fun i => Pullback.coset (R i).action ⟨g i,w i⟩) := by
    apply (t.drop (Num.const _ 1)).congr
    intro i
    rw [Rows.self]
    rfl
  have z := (Pullback.parts (fun i => (R i).action) (fun i => ⟨g i,w i⟩) h.size c).1
  apply Word.congr (z.compressed h.size)
  exact fun i => congrArg (Codec.permutation _).list.put (Fibers.compress_map (R i) (g i)).symm

theorem Known.names : Word Γ (fun i => First.Quartic.Restriction.names
    (p i).base ((p i).z.problem (p i).S)) :=
  First.Labels.writePair h.actors h.gens

theorem Known.grid :
    Word Γ (fun i => (Tables.Packet.matrixCodec (p i).x.s (p i).k).put
      (fun a b => ((p i).c a b).map (GeneratorCoset.project (p i).base.action))) := by
  let n := fun i => (p i).k
  let m := fun z : Σ i, Fin (n i) => n z.1
  let w := fun i => (Payload.cosetCodec (p i).x.s).option
  let c := fun i a b => ((p i).c a b).map (GeneratorCoset.project (p i).base.action)
  apply Restrict.vector_word (c := fun i => (w i).vector (n i)) (f := c) h.k
  apply Restrict.vector_word (c := fun z => w z.1)
    (f := fun z => c z.1 z.2) (h.k.liftFin n)
  exact h.cell (Δ := (Γ.bindFin n).bindFin m) (fun z => z.1.1) ⟨some ∘ some,fun _ _ => rfl⟩ (fun z => z.1.2)
    Sigma.snd ((Num.finIndex Γ n).liftFin m) (Num.finIndex (Γ.bindFin n) m)

theorem Known.rectangle :
    Word Γ (fun i => rect (p i).base (Label.Orbit.rows (p i).S (p i).τ (p i).i)
      (Label.Orbit.rows (p i).S (p i).τ (p i).i) (p i).c) := by
  have r := Rows.side (fun i => (p i).base) (fun i => (p i).τ) (fun i => (p i).i)
    h.size h.k h.motion h.start
  exact First.Labels.writePair r (First.Labels.writePair r
    (h.grid.congr (fun i => (matrix_rows (p i).S (p i).τ (p i).i (p i).c).symm)))

end GI.Quartic.TableRAM.Primitive.Labelled

