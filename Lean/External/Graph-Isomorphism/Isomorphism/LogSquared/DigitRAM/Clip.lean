module

public import Isomorphism.LogSquared.DigitRAM.Price
public import GIReduce.Bound.LogSquared.ScalarTable.Plain

@[expose] public section

/-! # Realizing the base request on the squared permutation domain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

open GI.RAM.ShortRead
open GI.Faithful.Window
open GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear
open GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
open GI.Quartic.Large.Linear.Jobs.ChartRAM
open GI.RAM.Quartic
namespace Base
variable (K : Cyclic.Block) {d n : ℕ}

def request (v : Faithful.Input d) : WindowCall.Request :=
  ⟨(task v).n,Central.clip (task v),Nat.le_self_pow (by decide : 2 ≠ 0) _,Central.clip_length _⟩

theorem clipped (q : Task) :
    compressGenerators q.gens = (Central.clip q).gens := by
  have k := Window.compress_map (MonoidHom.id (Perm q.n)) Function.injective_id
    (GI.Faithful.Relative.correct (MonoidHom.id (Perm q.n)) Function.injective_id)
    groupMember_spec q.gens
  simp only [MonoidHom.coe_id,List.map_id] at k
  exact k

theorem invoke {δ : α → ℕ} (v : ∀ i, Faithful.Input (δ i))
    (h : Word Γ (fun i => (v i).payload.encode)) :
    Plays Γ (fun i => [(request (v i)).event K])
      (fun i => (v i).encodeReply (GI.Faithful.Window.apply
        (Central.engine K).algorithm 1 (v i)).1) := by
  have hn := (WindowCall.source_word (v := v) h).1
  obtain ⟨gens,rep⟩ := WindowCall.mapped (v := v) h
  have hs := hn.mul hn
  have r : PermList Γ (fun i => (Central.clip (task (v i))).gens) :=
    Word.congr (gens.compressed hs) (fun i => congrArg (Codec.permutation _).list.put
      (clipped (task (v i))))
  have b : Word Γ (fun i => (Central.clip (task (v i))).encode) :=
    (hs.put.append (Word.append r (rep.inv hs))).append (WindowCall.marks hn)
  apply (Plays.ask b (fun i => ((request (v i)).event K).2)).finish
  intro β e hw
  exact WindowCall.receive (v := fun i => v (e i)) (h.reindex e)
    (fun i => ((Central.engine K).algorithm.run (task (v (e i)))).1) hw

def call (s t : GeneratorCoset (Perm n)) := request (Short.query s t)

theorem intersection {m : α → ℕ} (s t : ∀ i, GeneratorCoset (Perm (m i)))
    (hn : Num Γ m) (a : Word Γ (fun i => (Payload.cosetCodec (m i)).put (s i)))
    (b : Word Γ (fun i => (Payload.cosetCodec (m i)).put (t i))) :
    Plays Γ (fun i => [(call (s i) (t i)).event K])
      (fun i => Meet.tag (Short.run (s i) (t i) (Central.engine K)).1) := by
  have p := GI.RAM.First.Quartic.Inflation.Affine.ShortDomain.prepare s t
    (hn.put.append (a.append b))
  have g := invoke K (fun i => Short.query (s i) (t i)) (p.congr fun i =>
    (GI.RAM.First.Quartic.Inflation.Affine.ShortDomain.request (s i) (t i)).symm)
  exact g.congr (fun _ => rfl) (fun i => recover (s i) (t i) _)

end Base

end GI.LogSquared.DigitRAM
end
