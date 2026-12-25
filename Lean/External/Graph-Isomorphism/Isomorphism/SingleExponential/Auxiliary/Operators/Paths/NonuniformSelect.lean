module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformDemand
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformLeaves

@[expose] public section

/-!
# Routing the deterministic demand

Every first endpoint stays on one hand. Branch on that hand once, then
read the center, equalizer, target transfer and source values directly
in the native coordinates at each requested row.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

attribute [local irreducible] vertexNum pairDeck pairAt

namespace Task

variable (a : Task) (h : a.Full) (d : Hand) (e : a.v.1 = d) (j : a.deck.Index)

theorem vertex_eq :
    (⟨d, (a.ask h d e).c j⟩ : Vertex a.q.P a.q.R) = Row.v ⟨a,j⟩ :=
  (vertexAs_eq (a.row j).1 ((a.side j).trans e)).symm.trans (Row.v_def ⟨a,j⟩).symm

theorem source_eq (g : a.G) :
    pairFind a.N a.D a.n ⟨d, (a.ask h d e).c j⟩ (a.row j).2
      (a.q.localBasis d ((a.ask h d e).c j)).2 false g =
        some ((a.ask h d e).rules.U j g) := (Option.some_get _).symm

theorem target_eq :
    pairFind a.N a.D a.n ⟨d, (a.ask h d e).c j⟩ (a.row j).2
      (a.q.localBasis d ((a.ask h d e).c j)).2 true 1 =
        some ((a.ask h d e).rules.V j) := (Option.some_get _).symm

end Task

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem listed (h : Given Γ a) (f : ∀ i, (a i).Full)
    (d : Hand) (s : ∀ i, (a i).v.1 = d) :
    Listed Γ (fun i => (a i).q) d (fun i => (a i).ask (f i) d (s i)) := by
  refine ⟨h, (deckDisplay h).shown, ?_, ?_⟩
  · intro β Δ e inc j hj
    let r : β → Row := fun i => ⟨a (e i), j i⟩
    have v : Seen Δ r := ⟨h.weaken inc, hj⟩
    let x := fun i => (⟨d, ((a (e i)).ask (f (e i)) d (s (e i))).c (j i)⟩ :
      Vertex (r i).q.P (r i).q.R)
    let y := fun i => ((a (e i)).row (j i)).2
    have hx : ∀ i, x i = (r i).v := fun i => (a (e i)).vertex_eq _ _ _ _
    have hy : ∀ i, y i = (r i).u := fun i => ((r i).u_def).symm
    have hk := v.atEqualizer x y hx hy
    have ht := v.atUnit x y hx hy true (fun _ => 1) v.one
      (fun i => ((a (e i)).ask (f (e i)) d (s (e i))).rules.V (j i))
      (fun i => (a (e i)).target_eq _ _ _ _)
    have hv := vertexCenterOf v.given x
      (v.first.congr fun i => congrArg (fun z => ((r i).a.idx.symm z).val) (hx i).symm)
    exact ⟨hv,hk,ht⟩
  intro β Δ e inc j hj g hg
  let r : β → Row := fun i => ⟨a (e i), j i⟩
  have v : Seen Δ r := ⟨h.weaken inc, hj⟩
  exact v.atUnit (fun i => ⟨d, ((a (e i)).ask (f (e i)) d (s (e i))).c (j i)⟩)
    (fun i => ((a (e i)).row (j i)).2)
    (fun i => (a (e i)).vertex_eq _ _ _ _) (fun i => ((r i).u_def).symm) false g hg
    (fun i => ((a (e i)).ask (f (e i)) d (s (e i))).rules.U (j i) (g i))
    (fun i => (a (e i)).source_eq _ _ _ _ _)

theorem selectedOn (h : Given Γ a) (f : ∀ i, (a i).Full)
    (d : Hand) (s : ∀ i, (a i).v.1 = d) :
    PathAnswer.Physical Γ (fun i => (a i).q) (fun i => (a i).selected (f i)) :=
  (PathAnswer.Physical.selected (m := fun i => (a i).m) d
    (fun i => (a i).ask (f i) d (s i)) (fun i => (a i).paid (f i) d (s i))
    (listed h f d s)).congr fun i => ((a i).selected_eq _ _ _).symm

theorem selected (h : Given Γ a) (f : ∀ i, (a i).Full) :
    PathAnswer.Physical Γ (fun i => (a i).q) (fun i => (a i).selected (f i)) := by
  have side : Num Γ (fun i => bit ((a i).v.1 = Hand.right)) :=
    (vertexIsRightBit h (fun i => (a i).start.1) (startNum h).1).congr fun i => by
      rw [qVNum_eq]
  let P := fun i => (a i).v.1 = Hand.right
  apply PathAnswer.Physical.branch P side
  · let g := @Subtype.val α P
    exact selectedOn (Γ := Γ.reindex g) (a := a ∘ g)
      (h.weaken (e := g) ⟨id,fun _ _ => rfl⟩)
      (fun i => f (g i)) .right (fun i => i.property)
  let g := @Subtype.val α (fun i => ¬ P i)
  refine selectedOn (Γ := Γ.reindex g) (a := a ∘ g)
    (h.weaken (e := g) ⟨id,fun _ _ => rfl⟩) (fun i => f (g i)) .left ?_
  intro i
  cases e : (a i.val).v.1 with
  | right => exact (i.property e).elim
  | left => exact e

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
