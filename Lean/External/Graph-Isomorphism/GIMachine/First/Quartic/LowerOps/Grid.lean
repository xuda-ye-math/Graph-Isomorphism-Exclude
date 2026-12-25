module

public import GIMachine.First.Quartic.LowerOps.Constraints
public import GIMachine.First.Stage.Grid

@[expose] public section

/-!
# Preparing a complete trial grid

The prefix holds one copy of the starting coset. Each indexed entry
contributes the three projected constraints in their specified order.
-/

namespace GI.RAM.First.Quartic.LowerOps

open Formula GI.Tables
open Affine.Transversal (Job)

def imposeInput (z : Job) (a : Fin z.p.count) (u : z.H) :=
  Codec.nat.put z.s ++ (answer z (Orbit.start z.S.base) ++
    (Codec.nat.put z.reps.length ++
      Stage.gridBits fun i j => answers z (conditions z a u i j)))

variable {α : Type} {Γ : Context α} {z : α → Job}

theorem flat {n : α → ℕ} (hn : Num Γ n)
    (f : ∀ i, Fin (n i) → Bits) (hf : Word (Γ.bindFin n) (fun b => f b.1 b.2)) :
    Word Γ (fun i => (List.finRange (n i)).flatMap (f i)) := by
  apply (Word.tabulateFin hn (f := f) hf).congr
  intro i
  rw [List.ofFn_eq_map, List.flatMap_def]

theorem grid {n : α → ℕ} (hn : Num Γ n)
    (f : ∀ i, Fin (n i) → Fin (n i) → Bits)
    (hf : Word ((Γ.bindFin n).bindFin (fun b => n b.1)) (fun b => f b.1.1 b.1.2 b.2)) :
    Word Γ (fun i => Stage.gridBits (f i)) :=
  flat hn (fun i => Stage.rowBits (f i))
    ((hn.liftFin n).put.append (flat (hn.liftFin n) (fun b => f b.1 b.2) hf))

namespace Data

variable (h : Data Γ z) {u : ∀ k, (z k).H} {a : ∀ k, Fin (z k).p.count}
include h

theorem imposeInput (ha : Num Γ (fun k => (a k).val))
    (hu : Scan.Table Γ (fun k => (z k).v (u k))) :
    Word Γ (fun k => LowerOps.imposeInput (z k) (a k) (u k)) := by
  let n := fun k => (z k).reps.length
  let m := fun b : Σ k, Fin (n k) => n b.1
  have each := ((h.liftFin n).liftFin m).constraints
    (a := fun b => a b.1.1) (u := fun b => u b.1.1)
    (i := fun b => b.1.2) (j := Sigma.snd)
    ((ha.liftFin n).liftFin m) ((hu.liftFin n).liftFin m)
    ((Num.finIndex Γ n).liftFin m) (Num.finIndex (Γ.bindFin n) m)
  exact h.size.put.append (h.seed.append (h.count.put.append
    (grid h.count (fun k i j => answers (z k) (conditions (z k) (a k) (u k) i j)) each)))

theorem trial {i : ∀ k, (z k).L.Index} (ha : Num Γ (fun k => (a k).val))
    (hu : Scan.Table Γ (fun k => (z k).v (u k))) (hi : Num Γ (fun k => (i k).val)) :
    Word Γ (fun k => LowerOps.imposeInput (z k) (a k)
      (Fixed.OrbitLayer.target (z k).L (u k) (i k))) :=
  h.imposeInput (a := a) (u := fun k => Fixed.OrbitLayer.target (z k).L (u k) (i k))
    ha (h.target (j := i) (u := u) hu hi)

end Data

end GI.RAM.First.Quartic.LowerOps
