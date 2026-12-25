module

public import Isomorphism.LogSquared.WideRAM.Endpoint
public import Isomorphism.LogSquared.StairRAM.Back

@[expose] public section

/-! # Recover the original answer along the same projected path -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace FrameScan
open GI.Faithful.Layer
open GI.Quartic.Large.Linear.Engine
variable {y : α → Job} (hy : Job.Reads Γ y)

def output (z : Job) (b : (request z).pureTop.Reply) :=
  let a := z.sample.t.fromTop (path z) ((request z).read b)
  z.j.encodeReply (z.j.recoverSingle z.hd (z.sample.t.finishPairs a))

include hy
theorem back (b : ∀ i, (request (y i)).pureTop.Reply)
    (hb : Word Γ (fun i => (request (y i)).pureTop.wireReply (b i)))
    (good : ∀ i, (request (y i)).pureTop.Good (b i)) :
    Word Γ (fun i => output (y i) (b i)) := by
  let a := fun i => (path (y i)).ascending
  let z := fun i => (request (y i)).read (b i)
  have hz := fun i => (request (y i)).read_good (b i) (good i)
  have last := endpoint hy
  have read := Pairs.readTop hy.scan last a b hb good
  have ready := Pairs.recover_word hy.scan last a z read
  have bound := Pairs.recover_short (fun i => (y i).sample) (fun i => (path (y i)).last) a z hz
  have walk := Primitive.carry (traversal First.Quartic.Inflation.Solvable.solver)
    hy.scan hy.goal (fun i => path (y i)) (fun i => ⟨(y i).F.full,rfl⟩) _ ready bound
    (fun i => ⟨⟨(y i).sample.t.initial _ (a i) (hz i).1,fun _ => 0,Nat.zero_le _⟩,rfl⟩)
  exact Pairs.finish hy.scan _ walk
end FrameScan

end GI.LogSquared.Wide.Wire
end
