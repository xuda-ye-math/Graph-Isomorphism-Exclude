module

public import Isomorphism.LogSquared.TupleRAM.Quest

@[expose] public section

/-! # Computing the two subgroup membership columns for a trial -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

namespace Available

variable (w : Available Γ q)
include w

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Available Δ (fun z => q (e z)) := by
  refine ⟨w.order.weaken inc,w.bounds.weaken inc,w.leaves.weaken inc,
    Word.weaken (Γ := Γ) (w := fun i => pack (pack (q i).code) (q i).choices) w.trials inc,?_,?_⟩
  · exact w.point.weaken (Δ := Δ.bindFin fun z => (q (e z)).d.n) (e := fun z => ⟨e z.1,z.2⟩)
      ⟨Option.map inc.port,by rintro (_|j) z; rfl; exact inc.value j z.1⟩
  intro γ Λ f r
  exact w.fixes (Δ := Λ) (e := e ∘ f)
    ⟨r.port ∘ inc.port,fun j i => (r.value _ _).trans (inc.value j (f i))⟩

theorem lift (m : α → ℕ) : Available (Γ.bindFin m) (fun z => q z.1) :=
  w.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem fixed (h : Archive.Visible Γ (fun i => (q i).code) xs) :
    Num (Γ.bindFin fun i => (q i).d.n)
      (fun z => bit ((q z.1).d.rows.get z.2 ∈ (Star.fixed (q z.1).σ (xs z.1)).group)) := by
  let n := fun i => (q i).d.n
  let m := fun z : Σ i, Fin (n i) => (xs z.1).length
  simp only [Star.fixed_iff]
  apply First.Affine.Chart.Letters.every (Γ := Γ.bindFin n) (l := fun z => xs z.1)
    (p := fun z x => (q z.1).σ.act x ((q z.1).d.rows.get z.2) = x) (h.count.liftFin n)
  exact ((w.lift n).lift m).fixes (e := id) ⟨id,fun _ _ => rfl⟩ (fun z => z.1.2)
    ((Num.finIndex Γ n).liftFin m) (fun z => (xs z.1.1).get z.2) (h.liftFin n).entries

theorem terminal (h : Archive.Visible Γ (fun i => (q i).code) xs) :
    Num (Γ.bindFin fun i => (q i).d.n)
      (fun z => bit ((q z.1).d.rows.get z.2 ∈
        (last (q z.1).τ (q z.1).i (q z.1).σ (xs z.1)).group)) :=
  bit_and (w.fixed h) w.point

end Available

end GI.LogSquared.Wide.Wire.TuplePlay
end
