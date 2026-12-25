module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Observe
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Child

@[expose] public section

/-!
# Cut data for one row and factor retrieval by membership
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

structure Batch where
  x : Prime.Job
  i : x.I

namespace Batch

variable (b : Batch)

abbrev I := b.x.batch b.i
abbrev roll := b.x.a.C.p
abbrev stab := b.roll.action.stabilizer b.i
abbrev u := b.x.act.comp b.stab.subtype
abbrev K := b.x.N.A.complement b.I
abbrev M := b.x.localGroup b.i
abbrev f := b.x.localAct b.i
abbrev χ := b.x.N.A.watcher b.x.N.η b.roll b.i
abbrev H := b.χ.ker
abbrev lift := b.x.N.A.stabMap b.x.N.η b.roll b.i
abbrev kept := b.x.N.A.kept b.I
abbrev ys := b.x.elements b.i

theorem all (m : b.M) : m ∈ b.ys := b.x.N.R.elements_complete _ m

def Fits (g : b.stab) (m : b.M) := b.lift g * m.val⁻¹ ∈ b.K

theorem split (g : b.stab) :
    g ∈ b.H ↔ ∃ m ∈ b.ys, b.Fits g m := by
  constructor
  · intro hg
    let m := b.x.N.A.part b.I b.lift (b.x.N.A.rowStable b.x.N.η b.roll b.i) ⟨g,hg⟩
    exact ⟨m,b.all m,(b.x.N.A.remaining b.I b.lift
      (b.x.N.A.rowStable b.x.N.η b.roll b.i) ⟨g,hg⟩).property⟩
  · rintro ⟨m,_,hm⟩
    exact observed _ _ _ _ _ m ⟨_,hm⟩ (inv_mul_cancel_right _ _)

abbrev part (g : b.H) :=
  b.x.N.A.part b.I b.lift (b.x.N.A.rowStable b.x.N.η b.roll b.i) g

abbrev remainder (g : b.H) :=
  b.x.N.A.remaining b.I b.lift (b.x.N.A.rowStable b.x.N.η b.roll b.i) g

theorem unique (g : b.H) (m : b.M) (h : b.Fits g.val m) : m = b.part g := by
  apply (b.x.N.A.unique b.I (v := ⟨_,h⟩) (u := b.remainder g)
    (m := m) (n := b.part g) ?_).2
  exact (inv_mul_cancel_right _ _).trans
    (b.x.N.A.factorization b.I b.lift (b.x.N.A.rowStable b.x.N.η b.roll b.i) g).symm

def test (g : b.stab) (m : b.M) : Bool := by
  classical
  exact decide (b.Fits g m)

theorem test_iff (g : b.stab) (m : b.M) : b.test g m ↔ b.Fits g m := by
  classical
  exact decide_eq_true_iff

theorem chosen (g : b.H) : b.ys.find? (b.test g.val) = some (b.part g) := by
  have ok : b.Fits g.val (b.part g) := (b.remainder g).property
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨_,b.all _,(b.test_iff _ _).mpr ok⟩)
  exact hm.trans (congrArg some (b.unique g m ((b.test_iff _ _).mp (List.find?_some hm))))

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

structure Surface (Γ : Formula.Context α) (b : α → Batch) : Prop where
  visible : Visible Γ (fun i => (b i).x)
  rates : Rates Γ (fun i => (b i).x)
  shown : Shown Γ (fun i => board (b i).x.a) (fun i => (b i).I)

namespace Surface

variable (h : Surface Γ b)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Surface Δ (b ∘ e) :=
  ⟨h.visible.pull e k he,Rates.pull h.rates e k he,h.shown.pull e k he⟩

theorem liftFin (n : α → ℕ) : Surface (Γ.bindFin n) (b ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem elements : PermList Γ (fun i => (b i).ys.map (b i).f) :=
  h.visible.elements (fun i => (b i).i) h.shown h.rates

theorem bound : Num Γ (fun i => 48^(b i).I.card) :=
  Rates.cut h.rates h.visible.display.good (fun i => (b i).i) h.shown

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

