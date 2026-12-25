module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Scalar.Units
public import GIMachine.Quartic.Affine.Operators.Solvable
public import GIMachine.Quartic.Elimination.Span

@[expose] public section

/-!
# Recovering a scalar by evaluation at one vector

When the input vector is nonzero, evaluation is a linear equivalence.
Its inverse is computed by carrying all operator probes through the
augmented linear system. No representation of the scalar field beyond
its spanning operators is needed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Scalar

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra
open scoped IsMulCommutative

def multiplier (F : Frame) (t w : F.N.V) :=
  ((chart F).solve F.N.coords (F.N.action.evaluate t) w).getD 0

section

variable {α : Type} {Γ : Context α} {F : α → Frame}
    (h : Data Γ F) (t : ∀ a, (F a).N.V)
    (ht : Word Γ (fun a => (F a).row (t a)))

include h ht

theorem evaluate :
    Word Γ (fun a => (F a).rows
      ((chart (F a)).gens.map ((F a).N.action.evaluate (t a)))) := by
  let d := fun a => chart (F a)
  let n := fun a => (d a).gens.length
  have hw := Elimination.all_rows (p := fun a => (F a).p)
    (V := fun a => (F a).N.action.operators)
    (cs := fun a => (d a).tests) (xs := fun a => (d a).gens) h.opWidth h.opRows
  have he := (h.liftFin n).opEval (fun z => (d z.1).gens.get z.2)
    (fun z => t z.1) hw (ht.liftFin n)
  exact Elimination.map_rows (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (cs := fun a => (F a).N.coords.tests) (l := fun a => (d a).gens)
    (fun a => (F a).N.action.evaluate (t a))
    (Elimination.count (p := fun a => (F a).p) (V := fun a => (F a).N.action.operators)
      (cs := fun a => (d a).tests) (xs := fun a => (d a).gens) h.opRows) he

variable [∀ a, (F a).N.action.Scalar] (w : ∀ a, (F a).N.V)
    (hw : Word Γ (fun a => (F a).row (w a)))

include hw

theorem solve (hn : ∀ a, t a ≠ 0) :
    Word Γ (fun a => Elimination.row (chart (F a)).tests (multiplier (F a) (t a) (w a))) := by
  let e := fun a => LinearEquiv.ofBijective ((F a).N.action.evaluate (t a))
    ((F a).N.action.evaluate_bijective (hn a))
  apply (Operators.inverse (p := fun a => (F a).p)
    (V := fun a => (F a).N.action.operators) (W := fun a => (F a).N.V)
    (fun a => chart (F a)) (fun a => (F a).N.coords) e w h.prime h.opWidth h.width h.opRows
    (evaluate h t ht) hw).congr
  intro a
  have he : (chart (F a)).solve (F a).N.coords ((F a).N.action.evaluate (t a)) (w a) =
      some ((e a).symm (w a)) :=
    Operators.solve_equiv (chart (F a)) (F a).N.coords (e a) (w a)
  rw [multiplier,he]
  rfl

end

section

variable (F : Frame) [F.N.action.Scalar] (b : F.N.action.operators)

def preimage : Option (GeneratorCoset F.N.G) :=
  let _ := (chart F).decEq
  if hb : b = 0 then none else
    F.N.action.pullPower F.N.π F.N.points F.N.gens (F.N.action.makeUnit (chart F) b hb) 1

def fiber (t w : F.N.V) :=
  let _ := (chart F).decEq
  let _ := F.N.coords.decEq
  F.N.action.pullVector F.N.π F.N.points F.N.gens F.N.coords (chart F) t w

theorem null_fiber (w : F.N.V) : fiber F 0 w =
    (if bit (w = 0) = 1 then some ⟨F.N.gens,1⟩ else none) := by
  let _ := F.N.coords.decEq
  simp only [fiber,LinearRight.pullVector,ite_true,bit_eq]

theorem nonzero_fiber (t w : F.N.V) (ht : t ≠ 0) :
    fiber F t w = preimage F (multiplier F t w) := by
  rw [fiber,LinearRight.pullVector,ite_eq_right ht]
  rfl

end

variable {α : Type} {Γ : Context α} {F : α → Frame} [∀ a, (F a).N.action.Scalar]
    (h : Data Γ F) (mul : Multiplicative.Available)

include h mul

theorem preimage_word (b : ∀ a, (F a).N.action.operators)
    (hb : Word Γ (fun a => Elimination.row (chart (F a)).tests (b a))) :
    Word Γ (fun a => reply (F a).act (preimage (F a) (b a))) := by
  have hz := Elimination.vanishes (p := fun a => (F a).p)
    (V := fun a => (F a).N.action.operators) (fun a => chart (F a)) b hb
  apply cases_word hz
  · apply (Word.bit _ false).congr
    intro a
    dsimp only
    rw [preimage,dite_eq_left a.property]
    rfl
  · let e := @Subtype.val α (fun a => b a ≠ 0)
    let x := fun a : {a // b a ≠ 0} =>
      (F a.val).N.action.makeUnit (chart (F a.val)) (b a.val) a.property
    apply (pull (h.reindex e) mul x (hb.reindex e)).congr
    intro a
    dsimp only
    rw [preimage,dite_eq_right a.property]

theorem fiber_word (t w : ∀ a, (F a).N.V)
    (ht : Word Γ (fun a => (F a).row (t a))) (hw : Word Γ (fun a => (F a).row (w a))) :
    Word Γ (fun a => reply (F a).act (fiber (F a) (t a) (w a))) := by
  have hz := Elimination.vanishes (p := fun a => (F a).p)
    (V := fun a => (F a).N.V) (fun a => (F a).N.coords) t ht
  apply cases_word hz
  · let e := @Subtype.val α (fun a => t a = 0)
    have hy := Elimination.vanishes (p := fun a => (F a).p)
      (V := fun a => (F a).N.V) (fun a => (F a).N.coords) w hw
    have yes := (Word.bit Γ true).append (Word.append h.gens (Scan.Table.identity h.degree))
    apply ((Word.iteEq hy (Num.const _ 1) yes (Word.bit Γ false)).reindex e).congr
    intro a
    dsimp only [e,Function.comp_apply]
    rw [a.property,null_fiber]
    split
    · simp only [reply, Option.map_some, GeneratorCoset.project, GI.Faithful.Payload.cosetCodec,
        Codec.pair, Codec.option, Codec.via, map_one]
      rfl
    · rfl
  · let e := @Subtype.val α (fun a => t a ≠ 0)
    let b := fun a => multiplier (F (e a)) (t (e a)) (w (e a))
    have hb := solve (h.reindex e) (fun a => t (e a)) (ht.reindex e)
      (fun a => w (e a)) (hw.reindex e) (fun a => a.property)
    apply (preimage_word (h.reindex e) mul b hb).congr
    intro a
    rw [nonzero_fiber _ _ _ a.property]

end GI.RAM.First.Quartic.Inflation.Solvable.Scalar
