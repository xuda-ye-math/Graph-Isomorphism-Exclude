module

public import GIReduce.Bound.LogSquared.Labels.Margin
public import GIReduce.Bound.LogSquared.Wide.ShortTable
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Dispatch

@[expose] public section

/-!
# Table calls at a fixed outer frame

One common size bound applies to all three sites. The only degree
condition with a factor depending on the current frame concerns
the local action. The table answer must include a small list.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Linked
variable {G Q B : Type} [Group G] [Group Q] {s m n k a l W work calls fee : ℕ}
    {R : Numbered d s G} {t : Linked.Input d m s k n G Q}

structure Capacity (F : Frame j) (c : Rules) (w u N a : ℕ) (B : Type) : Prop where
  width : Wide.width d w + 1 ≤ N
  square : (Labels.allowance d N)^2 ≤ N
  bits : (2*N)^42 ≤ c.prices.bits.eval (scale d) j.measure
  cap : Gate.Cap j (2*N) u
  top : Nat.clog 2 (Nat.card B) ≤ F.scale*c.ambient.eval (d+2) (Nat.clog 2 j.measure+1)
  index : F.topLog = 0 → Nat.clog 2 (Nat.card B) ≤ (d+2+Nat.clog 2 j.measure)^c.index
  base : 4*a+1+Labels.allowance d N ≤ (F.maxLog+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1)

theorem Capacity.fits (h : Capacity F c w u N a B)
    (D : Input.MovingRows.Fit R a B) (x : Tables.Input G) (hx : x.measure R ≤ N) :
    Labels.Margin D.split F c w u N := by
  have hs := (x.header R).trans hx
  have hn : N ≤ 2*N := Nat.le_mul_of_pos_left _ (by decide)
  have hd := (Nat.add_le_add_right (Nat.succ_le_succ D.small) _).trans h.base
  refine ⟨?_,h.square,hd,h.bits,h.cap⟩
  refine ⟨le_rfl,(x.min_measure R).trans hx,by omega,h.width,(x.gens_le R).trans hx,
    (Nat.pow_le_pow_left hn _).trans h.bits,D.bound.trans h.top,
    (Nat.le_add_right _ _).trans hd,fun he => D.bound.trans (h.index he),?_⟩
  intro hj
  exact (Nat.add_le_add_left (Nat.pow_le_pow_left hn 3) _).trans (h.cap hj)

structure Match (F : Frame j) (c : Rules) (w u work calls s : ℕ) (x : Tables.Input G) where
  body : Dialogue F c w u (Tables.Answer G)
  exact : ∀ f, Checks f body → x.Good s (body.run f)
  priced : ∀ f, body.localCost f ≤ work ∧ (body.requests f).length ≤ calls

abbrev TablesAt (F : Frame j) (c : Rules) (w u N work calls : ℕ) :=
  ∀ {G : Type} [Group G] {s : ℕ} {R : Numbered d s G}
    (S : Ordinary.Table.Local.Split R) (x : Tables.Input G),
    x.measure R ≤ N → Labels.Margin S F c w u N →
    Match F c w u work calls s x

def small (S : Ordinary.Table.Local.Split R) (x : Tables.Input G)
    (h : SplitFrame.Fits S F c w u N (Wide.width d w)) (hd : x.rows ≤ d) (fee : ℕ) :
    Match F c w u fee 1 s x where
  body := SplitFrame.direct h x hd (hd.trans (width_lower d w)) fee
  exact := SplitFrame.direct_good h x hd _ fee
  priced f := by
    obtain ⟨h₁,h₂,_⟩ := SplitFrame.direct_price h x hd (hd.trans (width_lower d w)) fee f
    exact ⟨h₁.le,h₂⟩

end GI.LogSquared.Wide.Focused
end
