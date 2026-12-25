module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Column
public import GIMachine.First.Direct.Mask.Majority

@[expose] public section

/-!
# Testing the active natural letters

For a triple in one copy, construct the permutation supported on
that copy. Its induced row permutation is determined by this table,
even when its lift to the upper subgroup is not unique. Two finite
majority tests then decide activity for a single letter.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

namespace Natural.Data

open GI.RAM.First.Affine.Single.Marks (query_table distinct_num)
open GI.Tables.Label.Columns (column point)

variable {a : ℕ} {aut : Family a} {α : Type} {Γ : Context α} {c : α → Column aut}
    (h : Data Γ c)

include h

theorem triple (j : ∀ i, Fin (c i).r) (x y z : ∀ i, Fin (c i).v)
    (hj : Num Γ (fun i => (j i).val)) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) (hz : Num Γ (fun i => (z i).val)) :
    Num Γ (fun i => bit (Simple.Support.triple (Label.Marks.piece (c i).stabilizer (j i))
      (x i) (y i) (z i))) := by
  choose g inside act mem using fun i => Affine.Single.Marks.lift (c i).z aut (c i).hs
    (c i).τ (c i).hb (c i).p (j i) (x i) (y i) (z i)
  have key : Scan.Table Γ (fun i => (c i).move (g i)) :=
    Word.congr (query_table x y z j h.r h.v hj hx hy hz)
      (fun i => congrArg (Codec.permutation _).put (act i).symm)
  have row := transfer (fun i => (c i).move) (fun i => (c i).τ.toPerm)
    (fun i => (c i).z.U.gens)
    (fun i => Affine.Single.Marks.agrees (c i).z aut (c i).hs (c i).τ (c i).hb)
    (h.r.mul h.v) h.n h.letters h.rows g inside key
  have fixed := Direct.Mask.equal (x := fun i => (c i).τ.toPerm (g i) (c i).p)
    (y := fun i => (c i).p) (row.apply (j := fun i => (c i).p) h.p) h.p
  apply (bit_and (distinct_num x y z hx hy hz) fixed).congr
  intro i
  apply congrArg bit
  rw [Affine.Single.Marks.triple_iff]
  exact propext (and_congr_right fun _ => (mem i).symm)

theorem test (j : ∀ i, Fin (c i).r) (x : ∀ i, Fin (c i).v)
    (hj : Num Γ (fun i => (j i).val)) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => bit (x i ∈ Simple.Support.active (Label.Marks.piece (c i).stabilizer (j i)))) := by
  let v := fun i => (c i).v
  let m := fun z : Σ i, Fin (v i) => v z.1
  let Δ := (Γ.bindFin v).bindFin m
  let e := fun z : Σ i, Fin (m i) => z.1.1
  have sub := h.weaken (Δ := Δ) (e := e) ⟨some ∘ some,fun _ _ => rfl⟩
  apply Direct.Mask.test (fun i => Label.Marks.piece (c i).stabilizer (j i)) x h.v
  exact sub.triple (fun i => j (e i)) (fun i => i.1.2) (fun i => x (e i)) Sigma.snd
    ((hj.liftFin v).liftFin m) ((Num.finIndex Γ v).liftFin m)
    ((hx.liftFin v).liftFin m) (Num.finIndex (Γ.bindFin v) m)

theorem active :
    Num (Γ.bindFin fun i => (c i).marking.n) (fun j => bit (j.2 ∈ (c j.1).marking.active)) := by
  let n := fun i => (c i).r * (c i).v
  let e := @Sigma.fst α (fun i => Fin (n i))
  have sub := h.weaken (Δ := Γ.bindFin n) (e := e) ⟨some,fun _ _ => rfl⟩
  have coords := Affine.Chart.coordinates (Γ := Γ.bindFin n)
    (m := fun z => (c z.1).r) (n := fun z => (c z.1).v) Sigma.snd sub.v (Num.finIndex Γ n)
  apply (sub.test (fun z => column z.2) (fun z => point z.2) coords.1 coords.2).congr
  intro j
  exact congrArg bit (propext (Label.Marks.mem (c j.1).stabilizer j.2).symm)

end Natural.Data

end GI.Quartic.TableRAM.Primitive.Abelian

