module

public import GIE.Packing.Boundary

@[expose] public section

/-! # Equitability inherited from a stable split refinement -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow GIE.Closure
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z u v : V} {t h : ℕ}
variable {A B : Finset V}

def induced {C D : Type} (G : SimpleGraph V) (U : V → Prop) (c : V → C) (L : V → V → D)
    (t : ℕ) (A : V → Prop)
    (domain : ∀ ⦃x y⦄, c x = c y → (U x ↔ U y))
    (adj : ∀ ⦃x y a b⦄, U x → U y → U a → U b → L x a = L y b → (G.Adj x a ↔ G.Adj y b)) :
    Partition G t where
  active := U
  rel := final c L t A
  equiv := valid_final _ _ _ _
  preserve _ _ h := domain (below _ _ _ _ _ _ _ h).1
  split _ h := small h
  balance x y hx h := by
    have m := (factors (stable (c := c) (L := L) (t := t) (A := A))).1
    have v : refine L (final c L t A) x y := m.symm ▸ h
    obtain ⟨e,f⟩ := v.2
    refine ⟨e,fun z => ⟨(f z).1,fun a => ?_⟩⟩
    exact adj hx ((domain (below _ _ _ _ _ _ _ h).1).mp hx) a
      ((domain (below _ _ _ _ _ _ _ (f z).1).1).mp a) (f z).2

end GIE.Packing
