module

public import GIMachine.Auxiliary.SingleExponential.Double.OrbitEntry
public import GIMachine.First.Quartic.Projection.Inflation.Linear.Sites
public import Isomorphism.SingleExponential.Auxiliary.Double.Charged
public import Isomorphism.SingleExponential.Auxiliary.Double.Read
public import Isomorphism.SingleExponential.Auxiliary.Replay.Run
public import Isomorphism.SingleExponential.Auxiliary.Forest.Inspect

@[expose] public section

/-!
# Root of the tagged two-correction procedure

Every ordinary call starts at eight times its prime-field dimension.
The initial matrices and the packet both use the same ordered sublist.
Only the payload of a translated entry needs a separate length estimate.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.OrbitEntry

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest

variable {P : Type 1} (a : OrbitEntry P)

def data : Job ⊕ P → Bits
  | .inl j => false :: j.payload
  | .inr p => true :: a.payload p

abbrev normal (x : Node history a.read) := Displayed x.frame

abbrev Steps (c : ℕ) := ∀ x, a.normal x → x.Instruction a.normal c

variable {c : ℕ} (f : a.Steps c)

def contract : Contract history a.read c where
  Normal := a.normal
  inspect x := inspect x.frame
  restrict := f

def encoding : Adaptive.Encoding (a.contract f) where
  data := a.data
  forest z := Adaptive.TreeWire.encode (a.read z)
  normal _ h := Adaptive.DomainWire.encode h

def solve : Procedure := fun j =>
  ⟨(a.contract f).answer (.inl j) j.listed j.top, (a.contract f).answer_exact (.inl j) j.listed j.top,
    (a.contract f).answer_short (.inl j) j.listed j.top⟩

theorem initial_list (j : Job) :
    (Contract.root (B := history) (read := a.read) (.inl j) j.listed j.top).frame.l =
      j.listed :=
  QuarticProjection.Inflation.Linear.compress_twice j.read.D.test j.q.gens

theorem original (j : Job) :
    (a.solve f j).answer = (a.contract f).answer (.inl j) j.q.gens j.q.top := by
  have eq : Frame.initial history j.charged j.listed j.top =
      Frame.initial history j.charged j.q.gens j.q.top := by
    unfold Frame.initial Frame.make
    dsimp only
    have h : compressWith j.read.D.test j.listed = j.listed :=
      QuarticProjection.Inflation.Linear.compress_twice j.read.D.test j.q.gens
    simp only [h]
    rfl
  exact congrArg (fun y : Frame history j.charged =>
    (show Option (GeneratorCoset j.G) from ((a.contract f).solve ⟨.inl j,y⟩).value.answer)) eq

private theorem tag_size {q : Instance} {e b k : ℕ} (h : b ≤ Adaptive.volume q e ^ k) :
    b + 1 ≤ Adaptive.volume q e ^ (k + 1) :=
  Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by unfold Adaptive.volume; omega) (by omega))

variable {k : ℕ} (preserves : (a.contract f).Preserves a.space)
    (bound : ∀ p, (a.payload p).length ≤ Adaptive.volume (a.pending p) (a.env p) ^ k)

include preserves bound in
theorem compact : Adaptive.Compact (a.encoding f) a.space (max 26 k + 1) where
  preserves := preserves
  data
    | .inl j => tag_size (Tables.Size.up (by unfold Adaptive.volume; omega)
        j.charged_size (le_max_left 26 k))
    | .inr p => tag_size (Tables.Size.up (by unfold Adaptive.volume; omega)
        (bound p) (le_max_right 26 k))
  forest x := Tables.Size.up (by unfold Adaptive.volume; omega)
    (Adaptive.TreeWire.size (a.read x.p) x.frame.forest (a.space x.p)) (by omega)
  normal x h := Tables.Size.up (by unfold Adaptive.volume; omega)
    (Adaptive.DomainWire.size (a.space x.p) h) (by omega)

theorem inspector : Adaptive.Inspector (a.encoding f) := by
  apply Adaptive.ForestRAM.inspector (a.contract f) (a.encoding f) (fun _ => id)
    (fun _ _ => rfl) (fun _ _ => rfl)
  intro x
  change inspect x.frame = _
  cases inspect x.frame <;> rfl

include preserves bound in
theorem realizes (restrict : Adaptive.Restrictor (a.encoding f)) : Realizes (a.solve f) := by
  intro α Γ x h
  have r := h.read
  exact Adaptive.root (a.compact f preserves bound) (a.inspector f) restrict
    (fun i => .inl (x i)) (fun i => (x i).listed) (fun i => (x i).top)
    h.degree h.budget ((Word.bit Γ false).append h.data)
    (Adaptive.TreeWire.initial (fun i => (x i).charged) h.degree h.budget)
    r.labels ((Num.const Γ 8).mul r.dimension) r.env

end GI.RAM.Auxiliary.SingleExponential.Double.OrbitEntry
