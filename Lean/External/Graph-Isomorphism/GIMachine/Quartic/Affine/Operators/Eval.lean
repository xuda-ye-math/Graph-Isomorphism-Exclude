module

public import GIMachine.Quartic.Elimination.Solve

@[expose] public section

/-!
# Linear maps from their observations on a spanning list

The equation table recovers the input vector by solving the identity
map. Carrying the output probes through that same elimination evaluates
the desired map. This also handles repeated and dependent generators.
-/

namespace GI.RAM.Quartic.Operators

open Formula GI.FiniteAlgebra Elimination

section

variable {p : ℕ} [Fact p.Prime] {V W : Type}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

theorem solve_equiv (a : Coordinates (ZMod p) V) (b : Coordinates (ZMod p) W)
    (e : V ≃ₗ[ZMod p] W) (w : W) :
    a.solve b e.toLinearMap w = some (e.symm w) := by
  cases h : a.solve b e.toLinearMap w with
  | none => exact False.elim (a.solve_none b _ _ h _ (e.apply_symm_apply w))
  | some v => exact congrArg some (e.eq_symm_apply.mpr (a.solve_some b _ _ h))

def probes (cs : List (W →ₗ[ZMod p] ZMod p)) (T : V →ₗ[ZMod p] W) :=
  cs.map fun c => c.comp T

theorem row_probes (cs : List (W →ₗ[ZMod p] ZMod p)) (T : V →ₗ[ZMod p] W) (v : V) :
    row (probes cs T) v = row cs (T v) := by
  simp only [row,values,probes,List.map_map]
  rfl

theorem rows_probes (cs : List (W →ₗ[ZMod p] ZMod p)) (T : V →ₗ[ZMod p] W) (xs : List V) :
    rows (probes cs T) xs = rows cs (xs.map T) := by
  rw [rows,rows,List.map_map]
  apply congrArg Codec.nat.list.list.put
  apply List.map_congr_left
  intro v _
  rw [Function.comp_apply,values,values,probes,List.map_map]
  rfl

end

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V W : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    [∀ a, AddCommGroup (W a)] [∀ a, Module (ZMod (p a)) (W a)]

theorem strip {cs : ∀ i, List (V i →ₗ[ZMod (p i)] ZMod (p i))} {v : ∀ i, V i}
    (hs : Word Γ (fun i => result (cs i) (some (v i)))) :
    Word Γ (fun i => row (cs i) (v i)) :=
  (hs.drop (Num.const _ 1)).congr fun _ => rfl

theorem eval (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (cs : ∀ i, List (W i →ₗ[ZMod (p i)] ZMod (p i)))
    (T : ∀ i, V i →ₗ[ZMod (p i)] W i) (v : ∀ i, V i)
    (hp : Num Γ p) (ha : Num Γ (fun i => (a i).tests.length))
    (hc : Num Γ (fun i => (cs i).length))
    (hx : Word Γ (fun i => rows (a i).tests (a i).gens))
    (ht : Word Γ (fun i => rows (cs i) ((a i).gens.map (T i))))
    (hv : Word Γ (fun i => row (a i).tests (v i))) :
    Word Γ (fun i => row (cs i) (T i (v i))) := by
  let e := fun i => LinearEquiv.refl (ZMod (p i)) (V i)
  let d := fun i => probes (cs i) (T i)
  have h := solve_with a a (fun i => (e i).toLinearMap) v d hp
    (hc.congr fun i => by simp only [d,probes,List.length_map]) ha
    (ht.congr fun _ => (rows_probes ..).symm)
    (hx.congr fun i => by rw [show ⇑(e i).toLinearMap = id from rfl,List.map_id]) hv
  have hs : Word Γ (fun i => result (d i) (some (v i))) :=
    h.congr fun i => congrArg (result (d i)) (solve_equiv (a i) (a i) (e i) (v i))
  exact (strip hs).congr fun _ => row_probes ..

theorem inverse (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (b : ∀ i, Coordinates (ZMod (p i)) (W i))
    (e : ∀ i, V i ≃ₗ[ZMod (p i)] W i) (w : ∀ i, W i)
    (hp : Num Γ p) (ha : Num Γ (fun i => (a i).tests.length))
    (hb : Num Γ (fun i => (b i).tests.length))
    (hx : Word Γ (fun i => rows (a i).tests (a i).gens))
    (ht : Word Γ (fun i => rows (b i).tests ((a i).gens.map (e i))))
    (hw : Word Γ (fun i => row (b i).tests (w i))) :
    Word Γ (fun i => row (a i).tests ((e i).symm (w i))) := by
  apply strip
  apply (Elimination.solve a b (fun i => (e i).toLinearMap) w hp ha hb hx ht hw).congr
  intro i
  rw [solve_equiv]

end GI.RAM.Quartic.Operators
