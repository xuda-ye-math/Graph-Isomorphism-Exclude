module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Compile
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Prefix

@[expose] public section

/-!
# A uniform transcript loop with the enumeration scale

The compiler prepends a physical startup block before entering the
ordinary loop. The scale is not added to the caller's input and the
block does not inspect results beyond the current transcript prefix.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source

open GI.RAM
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

private def extend (p : Program) (A b : ℕ) (r : Routine) : Routine where
  code := .seq (.basic p) r.code
  A := 1+A+r.A*2^r.b
  b := max b r.b

private theorem charge (p : Program) (A b : ℕ) (r : Routine) (x : Source) {n : ℕ}
    (hn : n ≤ r.fee x.padded.total) :
    1+A*x.wideSize^b+n ≤ (extend p A b r).fee x.wideSize := by
  have h : 0 < x.wideSize := by unfold wideSize; omega
  have hp : x.padded.total ≤ 2 * x.wideSize := by
    simp only [padded,total,scale,wideSize,List.length_append,Codec.nat_length]
    omega
  have he := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp r.b))
  rw [Nat.mul_pow,← Nat.mul_assoc] at he
  change _ ≤ (1+A+r.A*2^r.b)*x.wideSize^(max b r.b)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.one_le_pow _ _ h)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (le_max_left _ _))))
    (he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (le_max_right _ _))))

theorem NextWide.compile {ok : Source → Prop} (next : NextWide ok) (m : ℕ) :
    ∃ r : Routine, ∀ x : Source, ok x → ∀ {X : Type*} (l : List X) (u v : X → Bits),
      l.map (fun q => (u q,v q)) = x.log →
      ∃ n, Eval (schedule m x.d u v) r.code (slot x.v) (slot x.answer) l n ∧
        n ≤ r.fee (2+x.d+(Scales.mk x.d).W+Timing.work x.d+x.v.length+x.log.length+
          (tape x.log).length) := by
  obtain ⟨p,A,b,start⟩ := prepend m
  obtain ⟨r,run⟩ := Next.compile (ok := paddedOk ok) (NextWide.next next) m
  refine ⟨extend p A b r,?_⟩
  intro x hx X l u v hl
  have init : Eval (schedule m x.d u v) (.basic p) (slot x.v) (slot x.padded.v) []
      (A*x.wideSize^b) :=
    .basic (fun a => start x a.base a.ports a.degree)
      (fun a => slot_free _ a _ (show 34+m ≤ 35+m by omega))
  obtain ⟨n,body,hn⟩ := run x.padded ⟨x,hx,rfl⟩ l u v hl
  exact ⟨_,init.seq body,charge p A b r x hn⟩

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source
