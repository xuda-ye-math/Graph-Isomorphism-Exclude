module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Dispatch
public import GIReduce.Bound.Ordinary.Elementary.Build
public import GIReduce.Vector.Affine.Entries.Number
public import GIMachine.Quartic.Affine.Descent.View
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIMachine.First.Cap.Log
public import GIMachine.Quartic.Binary.Product
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Affine requests on a common ordered permutation domain

The header is unchanged during the two recursive calls. It contains
the local degree, size, work allowance and the caller's private data.
The small-module test uses binary arithmetic even though its exponent
is computed in unary.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

/-- The recursion copies one unary field. No bound or pricing theorem is
    needed to interpret this field, which may be empty in a short replay. -/
class HeaderScale (allowance : outParam (ℕ → ℕ)) where
  value : ℕ → ℕ

instance HeaderScale.inherited {t : ℕ → ℕ} [Timing t] : HeaderScale t :=
  ⟨Timing.work⟩

abbrev HeaderScale.amount {t : ℕ → ℕ} [h : HeaderScale t] := h.value

end GI.Quartic.OrdinaryRAM

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.HeaderScale machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Faithful GI.Faithful.Inflated GI.Vector.Affine


abbrev Family (k : ℕ) := ∀ d, 5 ≤ d → AffineSolver d k

def header (d s : ℕ) (w : Bits) := Codec.nat.put d ++ (Codec.nat.put s ++
  (Codec.nat.put (HeaderScale.amount d) ++ w))

def arguments (h v t : Bits) := pair h (pair v t)

def enter (h v t : Bits) := false :: arguments h v t

def returned (a t : Bits) := false :: pair a t

section

variable {d p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d)

abbrev cover := N.numberedDomain.ρ.toPerm

def view (hn : N.points.Nodup) : Descent.View N (cover N) where
  e := N.number
  points := by
    rw [← show N.domain.points = N.points from List.dedup_eq_self.mpr hn]
    apply List.ext_getElem
    · rw [List.length_map,List.length_finRange]
      exact N.domain.length
    intro i hi hi'
    rw [List.getElem_map,List.getElem_finRange]
    exact Fin.ext (List.get_idxOf N.domain.nodup ⟨i, by simpa using hi⟩)
  action := by
    intro g x
    change N.number (N.π.act x g⁻¹) =
      N.number (N.π.act (N.number.symm (N.number x)) g⁻¹)
    rw [Equiv.symm_apply_apply]

def wire (x : Job N) := packet (cover N) x

def reply (r : N.Raw) := Solvable.reply (cover N) r

end

structure Request where
  d : ℕ
  hd : 5 ≤ d
  s : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [finite : Fintype P]
  [equal : DecidableEq P]
  M : GI.Vector.Affine.Frame.{0,0} p P d
  x : Job M
  h : M.Bounds s
  ordered : M.points.Nodup
  caller : Bits
  tape : Bits

attribute [instance] Request.prime Request.finite Request.equal

namespace Request

variable {α : Type} {Γ : Context α} (r : Request)

def head := header r.d r.s r.caller

def input := arguments r.head (wire r.M r.x) r.tape

def Small (k : ℕ) := r.M.bits ≤ (r.d+2+Nat.clog 2 r.s)^k

instance (k : ℕ) : Decidable (r.Small k) := by unfold Small; infer_instance

def tagged (k : ℕ) := decide (r.Small k) :: r.input

theorem read (f : α → Request) (h : Word Γ (fun i => (f i).input)) :
    Num Γ (fun i => (f i).d) ∧ Num Γ (fun i => (f i).s) ∧
    Num Γ (fun i => HeaderScale.amount (f i).d) ∧ Word Γ (fun i => (f i).head) ∧
    Data Γ (M := fun i => (f i).M) (fun i => cover (f i).M) (fun i => (f i).x) ∧
    Word Γ (fun i => (f i).tape) := by
  obtain ⟨hh,hw⟩ := readPair h
  obtain ⟨hv,ht⟩ := readPair hw
  obtain ⟨hd,hs⟩ := readNat hh
  obtain ⟨hs,hc⟩ := readNat hs
  exact ⟨hd,hs,(readNat hc).1,hh,Data.read hv,ht⟩

theorem test (k : ℕ) : Transform Request.input (fun a => a.tagged k) := by
  intro α Γ f h
  obtain ⟨hd,hs,_,_,hv,_⟩ := read f h
  have e := First.Cap.fixed_power ((hd.add (Num.const Γ 2)).add (First.Cap.log_num hs)) k
  have a := RAM.Quartic.Binary.pow (RAM.Quartic.Binary.ofNum hv.prime) hv.dimension
  have b := RAM.Quartic.Binary.pow (RAM.Quartic.Binary.ofNum (Num.const Γ 2)) e
  have ht : Num Γ (fun i => First.Image.bit ((f i).Small k)) := by
    apply (RAM.Quartic.Binary.le a b).congr
    intro i
    exact congrArg First.Image.bit (propext (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).symm)
  apply ((Word.iteEq ht (Num.const Γ 1) (Word.bit Γ true) (Word.bit Γ false)).append h).congr
  intro i
  dsimp only [tagged]
  by_cases hm : (f i).Small k
  · rw [ite_eq_left (First.Image.bit_true hm),decide_eq_true hm]
    rfl
  · rw [ite_eq_right (mt (First.Image.bit_eq _).mp hm),decide_eq_false hm]
    rfl

end Request

structure SmallRequest (k : ℕ) where
  r : Request
  small : r.Small k

namespace SmallRequest

variable {k : ℕ} (z : SmallRequest k) (A : Family k)

def answer :=
  (A z.r.d z.r.hd).run (z.r.s^2) z.r.x (z.r.h.fits z.small)

def output := reply z.r.M (z.answer A).1.answer

def command := false :: returned (z.output A) z.r.tape

end SmallRequest

def SmallProgram {k : ℕ} (A : Family k) : Prop :=
  Transform (fun z : SmallRequest k => z.r.input) (fun z => z.output A)

theorem SmallProgram.command {k : ℕ} {A : Family k} (h : SmallProgram A) :
    Transform (fun z : SmallRequest k => z.r.input) (fun z => z.command A) := by
  intro α Γ f hx
  have ht := (Request.read (fun i => (f i).r) hx).2.2.2.2.2
  exact (Word.const Γ [false,false]).append (writePair (h f hx) ht)

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
