module

public import Isomorphism.LogSquared.CoordinateRAM.PolarRow

@[expose] public section

/-! # A single unary field records whether the polar scan has stopped -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine
variable {s t : ∀ i, List (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

def polarWord {p k n : ℕ} [Fact p.Prime] {K V : Type}
    [Field K] [Algebra (ZMod p) K] [AddCommGroup V] [Module K V]
    (c : Basis (Fin k) (ZMod p) K) (b : Basis (Fin n) K V) (a : Bool × List (Dual K V)) :=
  Codec.nat.put (bit (a.1 = true)) ++ listWord c b a.2

variable {a₀ : ∀ i, Bool × List (Dual (K i) (V i))}

theorem polarPack (w : FormList Γ c b s) (hn : Num Γ n) (d : Bool) :
    Word Γ (fun i => polarWord (c i) (b i) (d,s i)) :=
  (Word.const Γ (Codec.nat.put (bit (d = true)))).append (w.pack hn)

theorem polarUnpack (w : Word Γ (fun i => polarWord (c i) (b i) (a₀ i))) :
    Num Γ (fun i => bit ((a₀ i).1 = true)) ∧ FormList Γ c b (fun i => (a₀ i).2) :=
  ⟨w.headField.congr fun _ => field_zero _ _,
   unpack ((w.afterFields (Num.const Γ 1)).congr fun _ => First.Restrict.after_one _ _)⟩

theorem polarLength (i : α) :
    (polarWord (c i) (b i) (a₀ i)).length ≤
      2 + buffer (p i) (Coordinates.fromBasis (c i)).tests.length (n i) (a₀ i).2.length := by
  rw [polarWord,List.length_append,Codec.nat_length]
  refine Nat.add_le_add ?_ (listLength (c := c) (b := b) (s := fun i => (a₀ i).2) i)
  unfold bit
  split <;> decide

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
