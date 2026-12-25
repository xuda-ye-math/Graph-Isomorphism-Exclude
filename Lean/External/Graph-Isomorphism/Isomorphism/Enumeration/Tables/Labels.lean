module

public import Isomorphism.Enumeration.Tables.Listed
public import GIReduce.Table.Quartic.Width
public import GIReduce.Table.Fixed.Prefix.Prepare
public import GIReduce.Table.Fixed.Estimates.Search.Price
public import GIReduce.Table.Quartic.Copies
public import GIReduce.Table.Fixed.Estimates.Radical.Faithful
public import GIReduce.Table.Primitive.Exhaustive

@[expose] public section

/-!
# Preparing the primitive traversal

Compute the radical and its simultaneous columns first. Refine just the
solvable interval, returning an empty interval at a trivial radical.
The first-factor witness used for the affine estimate is proof data.
-/

namespace GI.Tables.Fixed.Enumeration

open GI.Bound GI.Tables.Fixed.Radical

variable {d k : ℕ}

inductive Interval (x : ImageTask d k) (U : Node x)
  | empty (h : U.group ≤ (Node.bot x).group)
  | nonempty (tree : Prefix (Node.bot x) U)

structure Prepared (x : ImageTask d k) where
  z : Done x (exponent d)
  path : Interval x z.base
  price : ℕ

def splitRates (r : Rates) := supplement r (AtomSearch.extra r)

def baseRates (r : Rates) (d : ℕ) := Prefix.preparedRates (splitRates r) 10 (exponent d)

variable (r : Rates) (x : ImageTask d 10)

def prepare : Prepared x :=
  let z := decompose (splitRates r) x
  letI := z.1.base.leTest (Node.bot x)
  if h : z.1.base.group ≤ (Node.bot x).group then ⟨z.1,.empty h,z.2⟩
  else
    let I := (AtomSearch.search r d 10).splitter (splitRates r)
    let t := I.refineBelow x (Node.bot x) z.1.base (lt_of_le_not_ge bot_le h)
    ⟨z.1,.nonempty t.1,t.2 + z.2⟩

theorem prepare_result : (prepare r x).z = (decompose (splitRates r) x).1 := by
  dsimp only [prepare]
  split <;> rfl

theorem prepare_priced (main : GI.CFSG.Factors) (hd : 5 ≤ d) :
    (prepare r x).price ≤ (baseRates r d).localPrice.work.eval (Scales.mk d).P x.N := by
  let I := AtomSearch.search r d 10
  let z := decompose (splitRates r) x
  have hsize : Nat.card z.1.base.group ≤ SplitWork.threshold x :=
    z.1.toState.small_uniform.trans ((Nat.pow_le_pow_left x.rows 14).trans (Power.threshold x))
  have hb := decompose_priced (splitRates r) hd main x
  have hn : 2 ≤ x.N := le_trans (by decide) x.min_size
  apply le_trans _ (Monomial.plus_eval (Power.searchRates (splitRates r) 10).localPrice.work
    (Radical.Cost.total (splitRates r) (exponent d)) (Scales.mk d).P_pos hn)
  dsimp only [prepare]
  split
  · exact hb.trans (Nat.le_add_left _ _)
  rename_i h
  apply Nat.add_le_add _ hb
  have he := (I.splitter (splitRates r)).prefix_cost x
    (I.ask_price (splitRates r) (AtomSearch.priced r) x) (Node.bot x) z.1.base
    (lt_of_le_not_ge bot_le h) hsize
  have hu := Splitter.price_bound x (Search.rates (splitRates r) 10)
  apply le_trans ((Nat.le_add_right _ _).trans he)
  apply le_trans _ ((Nat.le_add_left _ _).trans hu)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans z.1.base.rank_bound))

end GI.Tables.Fixed.Enumeration

/-!
# A fixed listed action for the radical quotient

Choose the one-point row action once. The resulting full point action
has exactly the computed solvable base as its kernel. The same labels
serve every subsequent row action trivial on that base.
-/

namespace GI.Tables.Fixed.Enumeration

open GI.Tables.Fixed.Quartic
open GI.Enumeration GI.Simple GI.Tables.Label GI.Tables.Fixed.Radical

variable {H : Type} [Group H] {d k n m s : ℕ} {x : ImageTask d k}

def width (d : ℕ) := narrow d (exponent d)

theorem width_lower (hd : 5 ≤ d) : max d 20 ≤ width d := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hd' : d ≤ degreeExponent d := Nat.le_mul_of_pos_right _ (Scales.mk d).r_pos
  apply le_trans _ (Nat.pow_le_pow_right (Scales.mk d).P_pos
    (show exponent d ≤ sparseExponent (exponent d) 0 + 1 by unfold sparseExponent; omega))
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) (cutoff_lower d)

theorem width_order (d : ℕ) : workScale d ≤ 2 ^ width d := by
  apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  exact (work_le_cutoff d).trans
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (by unfold sparseExponent; omega))

theorem local_orders {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} {A : Finset (Fin n)} (h : Mixed p A d (width d)) (j : Fin m) :
    Nat.card (p.children j).action.toPerm.range ≤ 2 ^ width d := by
  rcases h j with hs | ⟨hs,_⟩
  · exact hs
  exact (Image.range_card _).trans ((Nat.factorial_le hs).trans
    ((factorial_le_work _).trans (width_order _)))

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

theorem order (main : GI.CFSG.Factors) (j : Fin (marks hd z).m) :
    Nat.card ((marks hd z).layer.children j).action.toPerm.range ≤ 2 ^ width d := by
  apply local_orders (A := (marks hd z).active)
  apply Combine.mixed hd (trivial x) (trivial_ker z) 0 z.columns
    (LocalCap.narrow_bound (automorphisms main d))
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

theorem listed (main : GI.CFSG.Factors) : ListedLayer (layer hd z D) d :=
  Copies.listed _ _ ((le_max_left _ _).trans (width_lower hd))
    (fun j => ((marks hd z).layer.local_order D.project j).trans (order hd z main j))

def policy (main : GI.CFSG.Factors) : Policy (layer hd z D) (width d) :=
  .listed fun j => (Copies.order _ _ j).trans
    (((marks hd z).layer.local_order D.project j).trans (order hd z main j))

theorem rows : 1 ≤ (width d + 1) * (marks hd z).n :=
  Nat.mul_pos (Nat.succ_pos _) (positive hd z)

theorem kernel :
    (Copies.points ((marks hd z).points.comap D.project) (width d)).toPerm.ker =
      z.base.group.comap D.project := by
  rw [GI.Tables.Fixed.Quartic.Copies.kernel,← z.kernel_eq hd (trivial x) (trivial_ker z) 0]
  ext g
  rw [Subgroup.mem_comap,RightAction.ker_iff_fixed,RightAction.ker_iff_fixed]
  rfl

end Labels
end GI.Tables.Fixed.Enumeration

/-!
# Recovering the numbered columns of a prepared radical

The radical profile records a base and a list of upper endpoints.
Each surviving chart is exactly the ordinary seed numbering computed
from its two endpoints. Thus recomputing the charts from the profile
preserves even the order of the points and clusters.
-/

namespace GI.Tables.Fixed.Enumeration

open GI.Enumeration GI.Simple GI.Tables.Fixed.Radical GI.Tables.Label

variable {d k : ℕ} {x : ImageTask d k} {B U : Node x}

theorem width_eq (d : ℕ) : width d = (Scales.mk d).r ^ 2 * (34 + exponent d) := by
  rw [width,narrow,Scales.P,← Nat.pow_mul,Nat.clog_pow _ _ (by decide)]
  congr 1
  unfold sparseExponent
  omega

theorem width_le (hd : 5 ≤ d) : width d ≤ 20317 * degreeExponent d := by
  have hr := log_square_le hd
  have h := Nat.mul_div_le (20282 * degreeExponent d) ((Scales.mk d).r ^ 2)
  rw [width_eq,exponent,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

def Canonical (z : State x (exponent d)) : Prop :=
  ∀ c ∈ z.columns, c.chart = .numbered c.step.context.seed.numbered (numbered c.step.context.seed)

namespace Canonical

variable {z : State x (exponent d)} (r : Rates)

theorem advance (hz : Canonical z) (h : z.base.group < z.current.group) :
    Canonical (z.advance (locator r d) h).1.val := by
  dsimp only [State.advance]
  split
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | he
    · rfl
    exact hz c he
  exact fun _ hc => False.elim (List.not_mem_nil hc)

theorem finish (n : ℕ) (h : z.weight < n) (hz : Canonical z) :
    Canonical (State.finish (locator r d) n z h).1.toState := by
  induction n generalizing z with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [State.finish]
    split
    · exact hz
    exact ih _ (advance r hz _)

theorem computed (x : ImageTask d k) : Canonical (decompose r x).1.toState :=
  finish r _ _ (fun _ hc => False.elim (List.not_mem_nil hc))

theorem prepared (x : ImageTask d 10) : Canonical (prepare r x).z.toState := by
  rw [prepare_result]
  exact computed _ _

def marking (step : Step B U) : Marking x.P :=
  let w := step.context.seed.numbered
  (Correcting.numbered (B := B) (U := U) (Labels.trivial x) 0 w.coordinates w.number
    (step.context.embeds w.coordinates w.positive) (numbered step.context.seed)).toMarking

def marks (l : List (Column B (exponent d))) : Marking x.P :=
  l.foldr (fun c m => (marking c.step).join m) (Marking.singleton x.P)

theorem marks_eq (hd : 5 ≤ d) (z : Done x (exponent d)) (hz : Canonical z.toState) :
    Labels.marks hd z = marks z.columns := by
  unfold Canonical at hz
  unfold Labels.marks Done.marking Combine.marks marks
  revert hz
  induction z.columns with
  | nil => exact fun _ => rfl
  | cons c cs ih =>
    intro hz
    rw [List.forall_mem_cons] at hz
    obtain ⟨U,step,chart⟩ := c
    obtain ⟨he,hcs⟩ := hz
    dsimp only at he
    rw [he]
    rw [List.foldr_cons,List.foldr_cons,ih hcs]
    rfl

end Canonical

end GI.Tables.Fixed.Enumeration

/-!
# Dimensions of the recovered label action

Every seed contributes one cluster per factor and exactly one point per
group element in each of those clusters. All points are active. These
bounds apply before the inert copies used in the final dispatch.
-/

namespace GI.Tables.Fixed.Enumeration.Canonical

open GI.Enumeration GI.Tables.Fixed.Radical GI.Tables.Label

variable {d k : ℕ} {x : ImageTask d k} {B U : Node x}

theorem points (r : Rates) (step : Step B U) :
    (marking step).points = (Column.locate (locator r d) step).1.space.action := rfl

theorem parent (step : Step B U) (i : Fin (marking step).n) :
    (marking step).layer.parent i =
      Columns.column (n := step.context.seed.order) (a := step.context.seed.numbered.count) i := rfl

variable (l : List (Column B (exponent d)))

theorem active : (marks l).active = Finset.univ := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    change Fin ((marking c.step).n + (marks cs).n) at i
    rcases Marking.Join.cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact ((marking c.step).mem_left (marks cs) j).mpr (Finset.mem_univ _)
    exact ((marking c.step).mem_right (marks cs) j).mpr (ih.symm ▸ Finset.mem_univ _)

theorem degree : (marks l).n ≤ ((marks l).m - 1) * workScale d + 1 := by
  have hm (u : List (Column B (exponent d))) : 1 ≤ (marks u).m := by
    induction u with
    | nil => exact le_rfl
    | cons c cs ih => exact ih.trans (Nat.le_add_left _ _)
  induction l with
  | nil => exact Nat.le_add_left _ _
  | cons c cs ih =>
    let n := c.step.context.seed.numbered.count
    change n * c.step.context.seed.order + (marks cs).n ≤
      (n + (marks cs).m - 1) * workScale d + 1
    rw [Nat.add_sub_assoc (hm cs),Nat.add_mul,Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left n (seed_order _)) ih

variable (z : State x (exponent d)) (hz : Canonical z)

include hz in
theorem clusters_eq : (marks z.columns).m = (z.columns.map Column.count).sum + 1 := by
  unfold Canonical at hz
  revert hz
  induction z.columns with
  | nil => exact fun _ => rfl
  | cons c cs ih =>
    intro h
    obtain ⟨he,hcs⟩ := List.forall_mem_cons.mp h
    obtain ⟨U,step,chart⟩ := c
    dsimp only at he
    rw [he,List.map_cons,List.sum_cons,Nat.add_assoc,← ih hcs]
    rfl

include hz in
theorem dimensions :
    (marks z.columns).m ≤ 13 * Nat.clog 2 x.b + 1 ∧
    (marks z.columns).n ≤ 13 * Nat.clog 2 x.b * workScale d + 1 := by
  have h := (clusters_eq z hz).le.trans (Nat.add_le_add_right z.width_uniform 1)
  exact ⟨h,(degree z.columns).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)⟩

end GI.Tables.Fixed.Enumeration.Canonical
