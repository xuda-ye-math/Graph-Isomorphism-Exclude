module

public import GIReduce.Table.Quartic.Copies
public import GIReduce.Table.Quartic.Listed
public import GIReduce.Table.Quartic.Width
public import GIReduce.Table.Fixed.Estimates.Radical.Faithful
public import GIReduce.Table.Primitive.Exhaustive

@[expose] public section

/-!
# A fixed listed action for the radical quotient

Choose the one-point row action once. The resulting full point action
has exactly the computed solvable base as its kernel. The same labels
serve every subsequent row action trivial on that base.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Quartic GI.Simple GI.Tables.Label GI.Tables.Fixed.Radical

variable {H : Type} [Group H] {d k n m s : ℕ} {x : ImageTask d k}

def width (d : ℕ) := narrow d (exponent d)

theorem width_lower (hd : 5 ≤ d) : max d 20 ≤ width d := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hd' : d ≤ d ^ 2 := Nat.le_self_pow (by decide) _
  apply le_trans _ (Nat.pow_le_pow_right (Scales.mk d).P_pos
    (show exponent d ≤ sparseExponent (exponent d) 0 + 1 by unfold sparseExponent; omega))
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) (cutoff_lower d)

theorem width_order (d : ℕ) : requestScale d ≤ 2 ^ width d := by
  apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  exact (request_le_cutoff d).trans
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (by unfold sparseExponent; omega))

theorem local_orders {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} {A : Finset (Fin n)} (h : Mixed p A d (width d)) (j : Fin m) :
    Nat.card (p.children j).action.toPerm.range ≤ 2 ^ width d := by
  rcases h j with hs | ⟨hs,_⟩
  · exact hs
  exact (Image.range_card _).trans ((Nat.factorial_le hs).trans
    ((factorial_le_request _).trans (width_order _)))

namespace Labels

variable (hd : 5 ≤ d) (z : Done x (exponent d))

def trivial (x : ImageTask d k) : RightAction x.P (Fin 1) := RightAction.ofPerm 1

theorem trivial_ker : z.base.group ≤ (trivial x).toPerm.ker := by
  rw [trivial,RightAction.toPerm_ofPerm]
  exact fun _ _ => MonoidHom.mem_ker.mpr rfl

def marks := z.marking hd (trivial x) (trivial_ker z) 0

theorem positive : 1 ≤ (marks hd z).n :=
  (Combine.positive hd (trivial x) (trivial_ker z) 0 z.columns).trans
    ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)

theorem order (j : Fin (marks hd z).m) :
    Nat.card ((marks hd z).layer.children j).action.toPerm.range ≤ 2 ^ width d := by
  apply local_orders (A := (marks hd z).active)
  apply Combine.mixed hd (trivial x) (trivial_ker z) 0 z.columns
    (LocalCap.narrow_bound (automorphisms d))
  simpa [width] using (le_max_right d 20).trans (width_lower hd)

theorem degree :
    (marks hd z).n ≤ 13 * Nat.clog 2 x.b *
      ((Scales.mk d).P ^ sparseExponent (exponent d) 0 + 2) + 1 :=
  (Combine.degree hd (trivial x) (trivial_ker z) 0 z.columns).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ z.toState.width_uniform) _)

theorem clusters : (marks hd z).m ≤ 26 * Nat.clog 2 x.b + 1 := by
  have := z.toState.width_uniform
  exact (Combine.clusters hd (trivial x) (trivial_ker z) 0 z.columns).trans (by omega)

variable (D : Projection d s x.b H x.P)

def layer := Copies.layer ((marks hd z).layer.comap D.project) (width d)

theorem listed : ListedLayer (layer hd z D) d :=
  Copies.listed _ _ ((le_max_left _ _).trans (width_lower hd))
    (fun j => ((marks hd z).layer.local_order D.project j).trans (order hd z j))

def policy : Policy (layer hd z D) (width d) :=
  .listed fun j => (Copies.order _ _ j).trans
    (((marks hd z).layer.local_order D.project j).trans (order hd z j))

theorem rows : 1 ≤ (width d + 1) * (marks hd z).n :=
  Nat.mul_pos (Nat.succ_pos _) (positive hd z)

theorem kernel :
    (Copies.points ((marks hd z).points.comap D.project) (width d)).toPerm.ker =
      z.base.group.comap D.project := by
  rw [Copies.kernel,← z.kernel_eq hd (trivial x) (trivial_ker z) 0]
  ext g
  rw [Subgroup.mem_comap,RightAction.ker_iff_fixed,RightAction.ker_iff_fixed]
  rfl

end Labels
end GI.Tables.Fixed.Quartic
