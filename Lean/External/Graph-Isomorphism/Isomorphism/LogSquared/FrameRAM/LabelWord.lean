module

public import Isomorphism.LogSquared.FrameRAM.LabelChain

@[expose] public section

/-! # One label filter from two visible cosets with exact failure propagation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.RAM.QuarticProjection GI.RAM.First.Affine.Chart
variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {S T : α → Type} [∀ i, Group (S i)] [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (u : ∀ i, S i →* Perm (n i)) (hu : ∀ i, Function.Injective (u i))
    (f : ∀ i, S i →* T i)

include hu in
theorem filter (hn : Num Γ n) (hy : Num Γ (fun i => Fintype.card (T i)))
    (hm : Seed.Matches Γ (fun i => test (f i)) (fun _ => 1) u)
    (z : ∀ i, Option (GeneratorCoset (S i × S i)))
    (h : Word Γ (fun i => Pullback.reply (Wreath.square (u i)) (z i))) :
    Word Γ (fun i => Pullback.reply (Wreath.square (u i)) (step (f i) (z i))) := by
  let c := fun i => (z i).getD ⟨[],1⟩
  apply Cyclic.shorten (fun i => Wreath.square (u i)) (fun i => Wreath.square_injective _ (hu i))
    (fun _ => groupMember) (fun _ => groupMember_spec) (fun i => (z i).bind (meet (f i)))
    (hn.add hn)
  have a := Cyclic.single (fun i => test (f i)) (fun _ => 1) u c hn hy hm
    (Pullback.content (fun i => Wreath.square (u i)) z (hn.add hn) h)
  apply (h.iteTop a (Word.bit _ false)).congr
  intro i
  dsimp only [c]
  cases z i <;> rfl

def room (n : ℕ) :=
  Payload.listBound (n+n) + Payload.permBound (n+n) + 1

theorem room_num (hn : Num Γ n) : Num Γ (fun i => room (n i)) := by
  have m := hn.add hn
  have one := Num.const Γ 1
  have perm := (m.add one).add (m.mul (m.add one))
  have sq := (m.mul m).congr (n := fun i => (n i + n i)^2) fun _ => (pow_two _).symm
  exact (((sq.add one).add (sq.mul perm)).add perm).add one

theorem compact {m : ℕ} {G : Type} [Group G] (w : G →* Perm m)
    (z : Option (GeneratorCoset (G × G)))
    (hl : ∀ p, z = some p → p.generators.length ≤ (m+m)^2) :
    (Pullback.reply (Wreath.square w) z).length ≤ room m := by
  cases z with
  | none => exact Nat.le_add_left 1 _
  | some p =>
    let v := p.project (Wreath.square w)
    change (true :: (Payload.cosetCodec (m+m)).put v).length ≤ _
    rw [List.length_cons]
    apply Nat.add_le_add_right (Payload.coset_length v _) 1
    rw [show v.generators = p.generators.map (Wreath.square w) from rfl,List.length_map]
    exact hl p rfl

end GI.LogSquared.FrameRAM.ListedPair
end
