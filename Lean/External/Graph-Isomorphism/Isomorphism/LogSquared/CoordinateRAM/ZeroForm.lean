module

public import Isomorphism.LogSquared.CoordinateRAM.FormBuild
public import Isomorphism.LogSquared.CoordinateRAM.TestLines
public import GIMachine.First.Image.Locate

@[expose] public section

/-! # Test the zero covector and the all-zero branch of a projection -/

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

theorem FormList.pull (w : FormList Γ c b s) {β : Type} {Δ : Context β} {e : β → α}
    (u : Inclusion Γ Δ e) : FormList Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => s (e z)) :=
  ⟨w.count.weaken u,fun {_ _} _ v r j hr hj => w.grid _ (chain u v) r j hr hj⟩

theorem Entries.isZero (h : Entries Γ c b x) (hc : Nonunit.Visible Γ c) (hn : Num Γ n) :
    Num Γ (fun i => bit (x i = 0)) := by
  have v : Num Γ (fun i => bit (∀ j, x i (b i j) = 0)) := by
    refine everyDigit (q := fun i j => x i (b i j) = 0) hn ?_
    intro β Δ l u j hj
    apply (Principal.equal_num (h l u j hj) (hc.weaken u).zero).congr
    intro z
    have inj : Function.Injective (row (Coordinates.fromBasis (c (l z))).tests) :=
      Codec.nat.list.injective.comp (values_injective (Coordinates.fromBasis (c (l z))))
    exact congrArg bit (propext inj.eq_iff)
  refine v.congr fun i => congrArg bit (propext ⟨fun h => (b i).ext h,?_⟩)
  intro e j
  rw [e]
  rfl

theorem FormList.vanish (w : FormList Γ c b s) (hc : Nonunit.Visible Γ c) (hn : Num Γ n) :
    Num Γ (fun i => bit (∀ y ∈ s i, y = 0)) := by
  have hv : Num Γ (fun i => bit (∀ j, (s i).get j = 0)) := by
    refine everyDigit (q := fun i j => (s i).get j = 0) w.count ?_
    intro β Δ l u j hj
    apply Entries.isZero (x := fun z => (s (l z)).get (j z))
      (b := fun z => b (l z)) _ (hc.weaken u) (hn.weaken u)
    intro γ Θ r v k hk
    exact w.grid _ (chain u v) (fun z => j (r z)) k (hj.weaken v) hk
  refine hv.congr fun i => congrArg bit (propext ⟨?_,fun h j => h _ (List.get_mem _ _)⟩)
  intro h y hy
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  exact h j

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
