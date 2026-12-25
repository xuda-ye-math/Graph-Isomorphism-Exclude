module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Ladder
public import Isomorphism.LogSquared.RelativeRAM.Coset.Point

@[expose] public section

/-! # The projected input action and the actual local leaf budget -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay RelativePowerPlay RelativeCosetPlay
variable {t : α → Tag} {d : α → Presentation} {u : α → Format} {m : α → ℕ}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

abbrev action (z : Tag) := Star.onRows z.child.action z.S.part

structure Site (Γ : Formula.Context α) (t : α → Tag) : Prop where
  screen : Screen Γ t
  width : Num Γ (fun i => RelativeClassPlay.cap (t i))
  point : Num Γ (fun i => (t i).S.point.val)

variable (s : Site Γ t)
include s

theorem target_ready : Ready Γ (fun i => target (t i)) :=
  input (T := fun i => (t i).part) (f := fun i => embed (t i)) s.screen.size
    (fun i => RelativeClassPlay.inject (t i)) (fun i => (t i).localGroup) s.screen.sublist

omit s in
theorem stabilizer_mem (z : Tag) {Y : Type} [Group Y] (f : Y →* (target z).G) (x : Y) :
    f x ∈ (RelativeCosetPlay.fixes z).group ↔ x ∈ ((action z).comap f).stabilizer z.S.point := by
  erw [RelativeCosetPlay.fixes,Star.fixed_iff,List.forall_mem_singleton]
  rfl

theorem test_at {β : Type} {Δ : Formula.Context β} {k : β → α}
    (inc : Inclusion Γ Δ k) {Y : β → Type} [∀ i, Group (Y i)]
    (f : ∀ i, Y i →* (target (t (k i))).G) (x : ∀ i, Y i)
    (h : Mark Δ (fun i => target (t (k i))) (fun i => f i (x i))) :
    Num Δ (fun i => bit (x i ∈ ((action (t (k i))).comap (f i)).stabilizer (t (k i)).S.point)) :=
  ((RelativeCosetPlay.fixed s.screen s.point).test inc (fun i => f i (x i)) h).congr
    fun i => congrArg bit (propext (stabilizer_mem (t (k i)) (f i) (x i)))

theorem point_test (v : CoordinateTable Γ u m d r)
    (e : ∀ i, Decoded (target (t i)).all (d i).table) :
    Num (Γ.bindFin fun i => (d i).n)
      (fun z => bit ((d z.1).rows.get z.2 ∈
        ((action (t z.1)).comap (e z.1).readout).stabilizer (t z.1).S.point)) :=
  test_at s (Δ := Γ.bindFin fun i => (d i).n) (k := Sigma.fst)
    (Y := fun z => (d z.1).G) ⟨some,fun _ _ => rfl⟩
    (fun z => (e z.1).readout) (fun z => (d z.1).rows.get z.2)
    (image_entries (target_ready s) v e)

set_option exponentiation.threshold 40008 in
theorem local_limit : Num Γ (fun i => (t i).k ^ 40008) :=
  Cap.fixed_power s.screen.size 40008

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
