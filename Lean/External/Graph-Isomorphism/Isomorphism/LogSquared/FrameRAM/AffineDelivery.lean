module

public import Isomorphism.LogSquared.FrameRAM.AffineView
public import Isomorphism.LogSquared.FrameRAM.AffineExact
public import Isomorphism.LogSquared.FrameRAM.Short
public import Isomorphism.LogSquared.FrameRAM.SharedShift

@[expose] public section

/-! # Pass the complete short answer back through the translated subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands
open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

variable {u : ∀ i, Stacks.Host (G i)}

def Delivered (Γ : Formula.Context α) (M : ∀ i, Layer (A i) (ZMod (p i)) (G i))
    (u : ∀ i, Stacks.Host (G i)) : Prop :=
  ∃ r : ∀ i, Stack.Reply (M i).labels,
    Word Γ (fun i => Solvable.reply (u i).act (r i).answer)

theorem Delivered.split {P : α → Prop} [DecidablePred P]
    (hp : Num Γ (fun i => bit (P i)))
    (yes : Delivered (Γ.reindex (@Subtype.val α P)) (fun i => M i.val) (fun i => u i.val))
    (no : Delivered (Γ.reindex (@Subtype.val α (fun i => ¬P i)))
      (fun i => M i.val) (fun i => u i.val)) : Delivered Γ M u := by
  obtain ⟨y,hy⟩ := yes
  obtain ⟨n,hn⟩ := no
  let r : ∀ i, Stack.Reply (M i).labels := fun i => if e : P i then y ⟨i,e⟩ else n ⟨i,e⟩
  refine ⟨r,cases_word hp ?_ ?_⟩
  · exact hy.congr fun i => by simp only [r,dite_eq_left i.property]
  · exact hn.congr fun i => by simp only [r,dite_eq_right i.property]


namespace Frame
variable (h : Frame Γ d u)
include h

variable [∀ i, Finite (G i)]
    {c : ∀ i, GeneratorCoset (G i)} (hc : ∀ i, Data.matched (M i) (c i))
    (hr : Scan.Table Γ (fun i => (u i).act (c i).rep))
    (hs : PermList Γ (fun i => (c i).generators.map (u i).act))

include hr in
theorem deliver (q : Node.Solved Γ (fun i => ((d i).affineJob (c i) (hc i) (u i)).node)) :
    Delivered Γ M u := by
  obtain ⟨r,z⟩ := q.shortReply h.degree
  let a : ∀ i, Stack.Reply (Data.smaller (M := M i) (c i)) := fun i =>
    ⟨(r i).answer,(r i).sound.trans ((d i).affine_exact (c i) (hc i) (u i)),(r i).short⟩
  refine ⟨fun i => Data.restore (c i) (hc i) (a i),?_⟩
  exact sharedShift (fun i => (u i).act) (fun i => (Tail.group (c i)).subtype)
    (fun i => (c i).rep) (fun i => (r i).answer) h.degree hr z

end Frame
end Bands

end GI.LogSquared.FrameRAM
end
