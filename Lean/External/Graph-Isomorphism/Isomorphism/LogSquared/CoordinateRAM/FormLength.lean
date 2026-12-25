module

public import Isomorphism.LogSquared.CoordinateRAM.FormWord

@[expose] public section

/-! # A uniform bit bound for an intermediate list of covectors -/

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

open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

def tapeSize (d w : ℕ) := d+1+d*(w+1+w)

theorem tapeLength (l : List Bits) (w : ℕ) (h : ∀ z ∈ l, z.length ≤ w) :
    (receipts l).length ≤ tapeSize l.length w := by
  rw [receipts,List.length_append,Codec.nat_length]
  apply Nat.add_le_add_left
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,wrap,List.length_append,Codec.nat_length,
      List.length_cons,Nat.succ_mul,add_comm (l.length * _)]
    have hx := h x List.mem_cons_self
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hx 1) hx)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem tapeNum {m w : α → ℕ} (hm : Num Γ m) (hw : Num Γ w) :
    Num Γ (fun i => tapeSize (m i) (w i)) :=
  (hm.add (Num.const Γ 1)).add (hm.mul ((hw.add (Num.const Γ 1)).add hw))

def buffer (p w n l : ℕ) := tapeSize l (tapeSize n (w+1+w*p))

theorem listLength (i : α) :
    (listWord (c i) (b i) (s i)).length ≤
      buffer (p i) (Coordinates.fromBasis (c i)).tests.length (n i) (s i).length := by
  let d := (Coordinates.fromBasis (c i)).tests
  unfold listWord buffer
  simp only [List.map_id_fun,id_eq]
  apply le_trans (tapeLength _ (tapeSize (n i) (d.length + 1 + d.length * p i)) ?_)
  · rw [List.length_map]
  intro z hz
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hz
  unfold formWord
  simp only [List.map_id_fun,id_eq]
  apply le_trans (tapeLength _ (d.length + 1 + d.length * p i) ?_)
  · rw [List.length_ofFn]
  intro v hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact Coeff.vector_length d (fun k => k (f (b i j)))

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
