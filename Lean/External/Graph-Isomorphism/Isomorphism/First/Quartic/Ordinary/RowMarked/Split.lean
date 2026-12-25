module

public import Isomorphism.First.Quartic.Ordinary.RowMarked.Columns
public import Isomorphism.First.Quartic.Ordinary.TableLocal.Interface

@[expose] public section

/-!
# The split supplied to a local table call

The lift chosen to define a split agrees with both original actions
after projection. Consequently the split columns of the table can
use the stabilizer columns without sorting or removing repetitions.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d m s k n a : α → ℕ}
    {G Q B : α → Type} [∀ b, Group (G b)] [∀ b, Group (Q b)]
    {t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b)}

open GI.Quartic.OrdinaryRAM.TableLocal

section

variable {G H B : Type} [Group G] [Group H] {d m s n u v a : ℕ}

theorem descent (R : Numbered d s G) (e : H →* G) (pick : G → H)
    (he : Function.RightInverse pick e) (f : H →* Perm u) (g : H →* Perm v)
    (hk : ∀ x, e x = 1 ↔ f x = 1 ∧ g x = 1)
    (hu : u ≤ s) (hv : v ≤ s) (ha : v ≤ 4*a)
    (hb : Nat.clog 2 (Nat.card f.range) ≤ Nat.clog 2 (Nat.card B))
    (x : H) :
    let S := (Linked.Input.MovingRows.descend R e pick he f g hk hu hv ha hb).split
    S.top (e x) = f x ∧ S.localAction (e x) = g x :=
  ⟨MonoidHom.liftOfRightInverseAux_comp_apply e pick he f (fun y h => ((hk y).mp h).1) x,
    MonoidHom.liftOfRightInverseAux_comp_apply e pick he g (fun y h => ((hk y).mp h).2) x⟩

theorem columns (x : Matching.Problem d m s n G) (v : x.Q →* H) (w : G →* H)
    (eqv : ∀ g : x.L, v (x.projection g) = w g.val) :
    x.numbered.gens.map v = x.coset.generators.map w := by
  let l := Service.fullList x.L x.coset.generators rfl
  have he : l.map x.L.subtype = x.coset.generators := Service.liftList_map _ _ _
  have ha : x.numbered.gens = l.map x.projection := by
    apply List.map_injective_iff.mpr x.Q.subtype_injective
    have ht : x.numbered.gens.map x.Q.subtype = x.coset.generators.map x.top :=
      Service.liftList_map x.Q _ (listGroup_map _ _).le
    rw [ht,List.map_map,← he,List.map_map]
    rfl
  rw [ha,List.map_map,← he,List.map_map]
  exact List.map_congr_left fun g _ => eqv g

end

namespace Probe

variable {i : ∀ b, Fin (k b)}
    {D : ∀ b, (t b).Probe (i b) (a b) (B b)}
    (h : Probe Γ t i D)
include h

theorem split (g : ∀ b, G b) :
    Given Γ (fun b => ((D b).problem (g b)).numbered) (fun b => ((D b).fit (g b)).split) := by
  refine ⟨h.topSize,h.localSize,?_,?_⟩
  · apply Word.congr h.ordinary
    intro b
    apply congrArg (Codec.permutation _).list.put
    symm
    apply columns ((D b).problem (g b)) _ (D b).ordinary
    intro y
    unfold Linked.Input.Probe.fit
    exact (descent _ _ _ _ _ _ _ _ _ _ _ y).1
  apply Word.congr h.small
  intro b
  apply congrArg (Codec.permutation _).list.put
  symm
  apply columns ((D b).problem (g b)) _ (D b).localAction
  intro y
  unfold Linked.Input.Probe.fit
  exact (descent _ _ _ _ _ _ _ _ _ _ _ y).2

end Probe
end GI.RAM.Quartic.Focus

