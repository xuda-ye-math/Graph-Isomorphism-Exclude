module

public import Isomorphism.LogSquared.CoordinateRAM.PointElimBasis

@[expose] public section

/-! # Apply each listed operator to every current row in generator-major order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
namespace BlockRun
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {G : α → Type} (ds : ∀ i, List (V i →ₗ[ZMod (p i)] ZMod (p i)))
    (gs : ∀ i, List (G i)) (op : ∀ i, G i → V i → V i)
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic.Elimination

structure Operators (Γ : Formula.Context α) : Prop where
  count : Num Γ (fun i => (gs i).length)
  applyAt : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (gs (e i)).length, Num Δ (fun i => (j i).val) →
    ∀ v : ∀ i, V (e i), Word Δ (fun i => row (ds (e i)) (v i)) →
      Word Δ (fun i => row (ds (e i)) (op (e i) ((gs (e i)).get (j i)) (v i)))

variable {ds gs op}

theorem Operators.pull (h : Operators ds gs op Γ)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Operators (fun i => ds (e i)) (fun i => gs (e i)) (fun i => op (e i)) Δ := by
  refine ⟨h.count.weaken inc,?_⟩
  intro γ Θ f nxt
  exact h.applyAt (e := e ∘ f) ⟨nxt.port ∘ inc.port,fun i z =>
    (nxt.value (inc.port i) z).trans (inc.value i (f z))⟩

theorem Operators.extend (h : Operators ds gs op Γ) (hd : Num Γ (fun i => (ds i).length))
    (xs : ∀ i, List (V i)) (hx : Word Γ (fun i => rows (ds i) (xs i))) :
    Word Γ (fun i => rows (ds i)
      (xs i ++ ((gs i) ×ˢ (xs i)).map (fun z => op i z.1 z.2))) := by
  let m := fun i => (gs i).length
  let n := fun z : Σ i, Fin (m i) => (xs z.1).length
  let Δ := (Γ.bindFin m).bindFin n
  have inc : Inclusion Γ Δ (fun z => z.1.1) := ⟨some ∘ some,fun _ _ => rfl⟩
  have hrow := all_rows (Γ := Γ.bindFin m) (cs := fun z => ds z.1)
    (xs := fun z => xs z.1) (hd.liftFin m) (hx.liftFin m)
  have a := h.applyAt inc (fun z => z.1.2) ((Num.finIndex Γ m).liftFin n)
    (fun z => (xs z.1.1).get z.2) hrow
  have r := Archive.product (f := fun i => row (ds i)) gs xs (fun i z => op i z.1 z.2)
    h.count (Elimination.count (cs := ds) (xs := xs) hx) a
  apply append_rows (cs := ds) (xs := xs) hx
  have w := map_rows (cs := ds) (l := fun i => ((gs i) ×ˢ (xs i)).map
    (fun z => op i z.1 z.2)) (fun _ => id) r.count r.entries
  simpa only [List.map_id] using w

end BlockRun

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
