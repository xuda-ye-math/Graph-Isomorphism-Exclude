module

public import Isomorphism.LogSquared.CoordinateRAM.FirstForm
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Array
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Visible

@[expose] public section

/-! # Pack and read the entire ordered list of forms -/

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

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

def formWord {p k n : ℕ} [Fact p.Prime] {K V : Type}
    [Field K] [Algebra (ZMod p) K] [AddCommGroup V] [Module K V]
    (c : Basis (Fin k) (ZMod p) K) (b : Basis (Fin n) K V) (x : Dual K V) :=
  receipts ((List.ofFn (fun j => row (Coordinates.fromBasis c).tests (x (b j)))).map id)

def listWord {p k n : ℕ} [Fact p.Prime] {K V : Type}
    [Field K] [Algebra (ZMod p) K] [AddCommGroup V] [Module K V]
    (c : Basis (Fin k) (ZMod p) K) (b : Basis (Fin n) K V) (s : List (Dual K V)) :=
  receipts ((s.map (formWord c b)).map id)

theorem Entries.pack (w : Entries Γ c b x) (hn : Num Γ n) :
    Word Γ (fun i => formWord (c i) (b i) (x i)) :=
  Archive.array (f := id)
    (xs := fun i j => row (Coordinates.fromBasis (c i)).tests (x i (b i j))) hn
    (w Sigma.fst (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ n))

theorem FormList.pack (w : FormList Γ c b s) (hn : Num Γ n) :
    Word Γ (fun i => listWord (c i) (b i) (s i)) := by
  let m := fun i => (s i).length
  have u : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Archive.visible (f := fun i => formWord (c i) (b i)) (l := s) w.count
  apply Entries.pack (b := fun z => b z.1) (x := fun z => (s z.1).get z.2) _ (hn.weaken u)
  intro β Δ l v j hj
  exact w.grid _ (chain u v) (fun z => (l z).2) j ((Num.finIndex Γ m).weaken v) hj

theorem unpack (w : Word Γ (fun i => listWord (c i) (b i) (s i))) :
    FormList Γ c b s := by
  have h : Archive.Visible Γ (fun i => formWord (c i) (b i)) s := w
  refine ⟨h.count,?_⟩
  intro β Δ e u r j hr hj
  have v := (h.pull e u.port u.value).get r hr
  exact Archive.Records.index (f := id) (n := fun z => n (e z))
    (xs := fun z k => row (Coordinates.fromBasis (c (e z))).tests
      ((s (e z)).get (r z) (b (e z) k))) v j hj

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
