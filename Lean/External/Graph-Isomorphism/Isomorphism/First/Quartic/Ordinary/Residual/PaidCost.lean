module

public import GIReduce.Bound.Height.Initial.Scale
public import Isomorphism.First.Quartic.Ordinary.Residual.Prepare

@[expose] public section

/-!
# One top insertion per replay turn

Only the entry needs to construct a top action. Store the transcript
above the low registers and preserve it during both preparation
steps. All price parameters depend on the two finite programs alone.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Prepare

open GI.RAM GI.RAM.Formula GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary

set_option exponentiation.threshold 1024

variable {m d : ℕ} {j : Internal d} (P : Prepare m) (K : Kernels)

def paidCode := Program.seq (reverseTape m)
  (.seq (Source.prepare.code (3+m)) (.seq P.code (program m K.code)))

def size (N : ℕ) := 6*(16+N) + 2*(16+N)^3 + 4 + N

theorem top_length (F : Frame j) : (topData F).length ≤ 2*j.measure + 1 + j.measure^3 := by
  have hd := (Nat.add_le_add_right F.degree_le 1).trans j.header.1
  have h := (Codec.permutation F.degree).list_length_le
    (j.cover.generators.map F.top) (j.measure^2)
    (fun x _ => (GI.RAM.Window.table_length x).trans (Nat.pow_le_pow_left hd 2))
  rw [List.length_map] at h
  have hp := Nat.mul_le_mul_right (j.measure^2) j.header.2.1
  rw [← Nat.pow_succ'] at hp
  change j.cover.generators.length * j.measure^2 ≤ j.measure^3 at hp
  rw [topData,List.length_append,Codec.nat_length]
  have := j.header.2.1
  omega

theorem input_size (F : Frame j) {N : ℕ} (hn : (packet F).length ≤ N) :
    (initialVisible F).length ≤ size N := by
  have hv : j.measure ≤ 16+N := (source F).visible.trans (Nat.add_le_add_left hn 16)
  have ht := top_length F
  have hp := Nat.pow_le_pow_left hv 3
  rw [initialVisible,List.length_cons,List.length_append,Codec.nat_length,visiblePacket,
    List.length_append,Driver.frame_length,size]
  omega

def cost (N : ℕ) :=
  1 + 17*N + (1 + Source.prepare.A * (N+1)^Source.prepare.b +
    (1 + P.A * (N+1)^P.b +
      OrdinaryRAM.A m K.code * (2 + size N + N +
        (16+N)^(GI.Bound.HeightScale.visitExponent) * (K.factor * (16+2*N)^K.power))^OrdinaryRAM.b))

theorem polynomial : Poly (P.cost K) := by
  have arg := Poly.input.add (Poly.const 1)
  have measure := (Poly.const 16).add Poly.input
  have wire := ((((Poly.const 6).mul measure).add
    ((Poly.const 2).mul (First.Stage.power measure 3))).add (Poly.const 4)).add Poly.input
  have scope := (Poly.const 16).add ((Poly.const 2).mul Poly.input)
  have n := (First.Stage.power measure (GI.Bound.HeightScale.visitExponent)).mul
    ((Poly.const K.factor).mul (First.Stage.power scope K.power))
  have outer := (Poly.const 1).add ((Poly.const 17).mul Poly.input)
  have first := (Poly.const 1).add ((Poly.const Source.prepare.A).mul
    (First.Stage.power arg Source.prepare.b))
  have second := (Poly.const 1).add ((Poly.const P.A).mul (First.Stage.power arg P.b))
  exact outer.add (first.add (second.add ((Poly.const (OrdinaryRAM.A m K.code)).mul
    (First.Stage.power ((((Poly.const 2).add wire).add Poly.input).add n) OrdinaryRAM.b))))

theorem bound : ∃ c r : ℕ, ∀ N, 1 ≤ N → P.cost K N ≤ c * N^r := by
  obtain ⟨c,r,h⟩ := P.polynomial K
  refine ⟨c*2^r,r,fun N hN => (h N).trans ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

def coefficient := (P.bound K).choose
def exponent := (P.bound K).choose_spec.choose

theorem total {N : ℕ} (h : 1 ≤ N) : P.cost K N ≤ P.coefficient K * N ^ P.exponent K :=
  (P.bound K).choose_spec.choose_spec N h

end GI.Quartic.OrdinaryRAM.Prepare
