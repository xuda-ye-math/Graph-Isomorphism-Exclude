module

public import GIReduce.Bound.LogSquared.Listed.Pack
public import GIReduce.Bound.Inflation.Chief

@[expose] public section

/-!
# One short string call on a diagonal packet

The degree of the test, not the size of the original paired cover,
controls both the string domain and the charge.
-/

set_option autoImplicit false
namespace GI.LogSquared.Chief
open GI.Faithful GI.Faithful.Layer
open GI.LogSquaredBudget (domain coefficient sum product power)
variable {d j k N a b c e : ℕ} {t : TopQuestion d} {B U : Slice t.J}

variable {D : ℕ} (K : Cyclic.Block) (x : Faithful.Input D) (hx : 2 ≤ x.degree)

include hx in
theorem fits : (Window.task x).gens.length ≤ (Window.task x).n^2 := by
  have h₂ : 2 ≤ x.degree * x.degree := hx.trans (Nat.le_mul_of_pos_right _ (by omega))
  change ((Window.source x).generators.map _).length ≤ (x.degree*x.degree)^2
  rw [List.length_map,sq]
  exact (Window.source_length x).trans (Nat.mul_le_mul_right _ h₂)

def test (hx : 2 ≤ x.degree) : x.Reply :=
  Window.restore x (K.solve x.degree (Window.task x) (sq _).ge (fits x hx))

theorem good : x.Good (test K x hx) :=
  Window.restore_good x _ (K.valid _ _ _ _)

open GI.Faithful.Inflated
variable {w : PerfectStep B U} (R : w.Action a) (z : GeneratorCoset (t.Source × t.Source))

abbrev packet (N : ℕ) := Inflated.test (number t R N) (Inflated.image t R) z

theorem two (N : ℕ) : 2 ≤ (packet R z N).degree := by
  rw [packet,test_degree]
  have := t.positive
  omega

theorem short (hq : t.q = 1) (hn : R.n ≤ Listed.limit d N k) :
    (packet R z N).degree ≤ Listed.limit d N (k+2) := by
  rw [packet,test_degree,hq,one_mul]
  have ht := LogSquaredBudget.domain_two d N
  have hp : 1 ≤ Listed.limit d N k := Nat.one_le_pow _ _ (by omega)
  have he : Listed.limit d N (k+2) = Listed.limit d N k * domain d N ^ 2 :=
    pow_add _ (k+1) 2
  rw [he]
  exact le_trans (by omega : 1+R.n+(1+R.n) ≤ Listed.limit d N k * 2^2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

end GI.LogSquared.Chief
