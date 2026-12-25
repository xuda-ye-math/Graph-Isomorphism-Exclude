module

public import Isomorphism.LogSquared.TupleRAM.Endpoints

@[expose] public section

/-! # Uniform membership columns for both endpoints and the terminal subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

abbrev Column (Γ : Formula.Context α) (q : α → Quest) (S : ∀ i, Subgroup (q i).d.G) :=
  Num (Γ.bindFin fun i => (q i).d.n)
    (fun z => bit ((q z.1).d.rows.get z.2 ∈ S z.1))

namespace Available
variable (w : Available Γ q) (j : ∀ i, Fin ((q i).chosen.length+1))
    (hj : Num Γ (fun i => (j i).val))
include w

theorem leaf :
    Column Γ q (fun i => (last (q i).τ (q i).i (q i).σ (q i).chosen).group) :=
  w.terminal (xs := fun i => (q i).chosen) w.chosen

include hj

theorem high : Column Γ q (fun i => upper (q i) (j i)) :=
  w.fixed (xs := fun i => (q i).chosen.drop (j i).val) (tailRows w.chosen hj)

theorem low : Column Γ q (fun i => lower (q i) (j i)) := by
  let n := fun i => (q i).d.n
  have f := w.fixed (tailRows w.chosen (hj.sub (Num.const Γ 1)))
  have z := Binary.le (Binary.ofNum hj) (Binary.ofNum (Num.const Γ 0))
  exact (bit_and f (bit_not (bit_and (z.liftFin n) (bit_not w.point)))).congr
    fun _ => congrArg bit (propext (lower_iff _ _ _)).symm

end Available

theorem column_pull {S : ∀ i, Subgroup (q i).d.G} (h : Column Γ q S)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Column Δ (fun i => q (e i)) (fun i => S (e i)) :=
  Num.weaken (Γ := Γ.bindFin fun i => (q i).d.n) h (Δ := Δ.bindFin fun z => (q (e z)).d.n) (e := fun z => ⟨e z.1,z.2⟩)
    ⟨Option.map inc.port,by rintro (_|j) z; rfl; exact inc.value j z.1⟩

end GI.LogSquared.Wide.Wire.TuplePlay
end
