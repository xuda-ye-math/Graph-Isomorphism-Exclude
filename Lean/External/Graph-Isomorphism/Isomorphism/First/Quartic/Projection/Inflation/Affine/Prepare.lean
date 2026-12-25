module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Matrices
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Bounds
public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Characteristic
public import GIMachine.First.Layer.Mark

@[expose] public section

/-!
# Compiling a complete affine input on register zero

The original packet is consumed. The transformed packet keeps the size
bound and the paired representative, followed by the exact frame data.
The representative remains available to translate the eventual answer.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open Formula First GI.Faithful GI.Faithful.Layer GI.Tables
open GI.Quartic.Inflation (capacity enough size_le)
open GI.RAM.First.Quartic.Inflation.Affine (Chart input input_bound)

section Build

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    {B U : ∀ a, Slice (t a).J} {j : ∀ a, Fin (t a).q}
    {p : ∀ a, GeneratorCoset ((t a).Source × (t a).Source)}
    (h : Linear.Read Γ N t B U j p) [v : ∀ a, (B a).VectorLayer (U a)]

include h v in
theorem chart : Chart Γ t B U j :=
  ⟨⟨h.packet.degree,h.packet.blocks,h.slot⟩,
    Linear.characteristic_num B U v h.packet.degree h.lower h.upper,h.lower,h.upper⟩

include h in
theorem prepare_word
    (hb : ∀ a, (t a).J.cover.denominator ≤ (B a).group)
    (e : ∀ a, Site ((t a).quotient (B a)) ((B a).passage (U a) (v a).strict.le) (j a) (p a)) :
    Word Γ (fun a => Codec.nat.put (N a) ++
      (Driver.frame ((Codec.permutation _).put (Wreath.square (t a).faithful (p a).rep)) ++
      input (t a) (B a) (U a) (hb a) (e a))) := by
  obtain ⟨hg,hr⟩ := h.parts
  have hw := (chart h).input_word hb e hg hr
  exact h.size.put.append ((First.Listed.Pack.frame_word hr).append hw)

end Build

structure Call where
  d : ℕ
  N : ℕ
  t : TopQuestion d
  B : Slice t.J
  U : Slice t.J
  hb : t.J.cover.denominator ≤ B.group
  v : B.VectorLayer U
  j : Fin t.q
  a : GeneratorCoset (t.Source × t.Source)
  e : Site (t.quotient B) (B.passage U v.strict.le) j a

namespace Call

variable (z : Call)

def request := Linear.request z.N z.t z.B z.U z.j z.a

def saved := (Codec.permutation _).put (Wreath.square z.t.faithful z.a.rep)

def data := input z.t z.B z.U z.hb (v := z.v) z.e

def prepared := Codec.nat.put z.N ++ (Driver.frame z.saved ++ z.data)

def setup : Level.Routine request prepared := by
  letI : ∀ x : Call, x.B.VectorLayer x.U := Call.v
  have h := Linear.request_read (d := Call.d) (N := Call.N) (t := Call.t)
    (B := Call.B) (U := Call.U) (j := Call.j) (a := Call.a) (Restrict.input request)
  exact Level.compile (prepare_word h Call.hb Call.e)

variable {i : ℕ} (hd : 5 ≤ z.d) (h : BeyondPowers i z.N z.t)
    (hl : 2^z.a.generators.length ≤ Nat.card (z.t.Source × z.t.Source))

include hd h hl

theorem size : z.prepared.length ≤ (capacity z.d i z.N)^18 := by
  have hC := enough (d := z.d) i (z.t.min_measure.trans h.1.1.1.1)
  have h₂ : 2 ≤ capacity z.d i z.N := by omega
  have hp : z.t.affineInput + 1 ≤ capacity z.d i z.N := by
    have hT := z.t.min_measure
    have hx := Size.plus (show 2 ≤ z.t.measure by omega)
      (le_refl (z.t.measure^6)) (Size.one (show 1 ≤ z.t.measure by omega))
    exact (Layer.grow z.t h.1.1.1.1 hx (by decide : 7 ≤ 26*1)).trans
      (by rw [pow_one]; exact GI.Quartic.Inflation.ordinary_le hd i z.N)
  have hb := (input_bound z.t z.B z.U z.hb (v := z.v) z.e hl).trans
    (Nat.pow_le_pow_left hp 16)
  have hs : z.saved.length ≤ (capacity z.d i z.N)^2 :=
    Size.permutation (paired_degree hd h) _
  have hn := Size.add h₂ (Size.one (size_le z.d i z.N)) (Size.one (by omega : 1 ≤ capacity z.d i z.N))
  rw [prepared,List.length_append,Codec.nat_length,List.length_append]
  exact Size.plus h₂ hn (Size.plus h₂ (frame_bound hC hs) hb)

theorem run (k : ℕ) (s : State) (hs : Clean k s) :
    RunsTo (setup.code (k+3)) (s.set 0 z.request) (s.set 0 z.prepared)
      (setup.A * (capacity z.d i z.N)^(11*setup.b)) := by
  have hh : high (k+3) (s.set 0 z.request) :=
    fun j hj => (s.set_other (by omega : j ≠ 0) _).trans (hs j (.inr (by omega)))
  have r := setup.run (k+3) z _ hh (State.set_here ..)
  rw [State.set_set] at r
  have hC := enough (d := z.d) i (z.t.min_measure.trans h.1.1.1.1)
  have hw : z.request.length+1 ≤ (capacity z.d i z.N)^11 :=
    Size.plus (by omega) (request_bound hd h z.B z.U z.j z.a hl)
      (Size.one (by omega : 1 ≤ capacity z.d i z.N))
  apply r.mono
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)

end Call
end GI.RAM.QuarticProjection.Inflation.Affine
