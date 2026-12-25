module

public import GIMachine.First.Atom.Route.Split

@[expose] public section

/-!
# A smaller block action or a smaller action inside the kernel

When the block action is faithful, only the point numbering changes.
Otherwise, the kernel preserves the first block. Its generators have
length at most the square of the old degree, so the same packet bound
applies even when the next call is made from the kernel.
-/

noncomputable section

namespace GI.RAM.First.Atom.Route.Coarse

open GI.Service

variable (v : View) (s : List v.G) (hs : listGroup s = ⊤) (P : Partition v.D)

include hs in
theorem faithful (ht : Service.trivial (P.kernel s)) :
    Function.Injective P.action.toPerm :=
  (MonoidHom.ker_eq_bot_iff _).mp ((P.kernel_eq s hs).symm.trans ((trivial_iff _).mp ht))

abbrev K := P.action.toPerm.ker

include hs in
theorem nontrivial (ht : ¬Service.trivial (P.kernel s)) : Nontrivial (K v P) :=
  (K v P).nontrivial_iff_ne_bot.mpr
    (fun hb => ht ((trivial_iff _).mpr ((P.kernel_eq s hs).trans hb)))

abbrev restricted := v.restrict (K v P)
abbrev generators := fullList (K v P) (P.kernel s) (P.kernel_eq s hs)

theorem generated : listGroup (generators v s hs P) = ⊤ := fullList_eq _ _ _

theorem length : (generators v s hs P).length ≤ v.n ^ 2 := by
  rw [generators,fullList,liftList_length]
  exact (P.kernel_length s).trans (Nat.pow_le_pow_left v.size.le 2)

variable [Nontrivial v.G] [Nontrivial v.X] (hp : P.r ≠ ⊤)
    (hc : Fintype.card (Quotient P.r) < Fintype.card v.X)

abbrev predicate : v.X → Prop := P.r v.D.first

def quotient (ht : Service.trivial (P.kernel s)) : Job :=
  child (P.domain (faithful v s hs P ht)) s hs

def route : Port v.n s.length := by
  if ht : Service.trivial (P.kernel s) then
    exact Port.call (quotient v s hs P ht) (hc.trans_le v.size.le) (le_max_left _ _)
  else
    exact Port.widen (@Stable.route (restricted v P) (generators v s hs P) (generated v s hs P)
      (predicate v P) (P.dec v.D.first) (P.stable v.D.first) ⟨v.D.first,P.r.refl _⟩
      (P.exists_other hp v.D.first) (nontrivial v s hs P ht)) (length v s hs P)

def result : Piece v.G (Fintype.card v.X) := by
  if ht : Service.trivial (P.kernel s) then
    exact ((P.domain (faithful v s hs P ht)).piece s hs).weaken hc.le
  else
    exact v.D.elevate s hs (@Stable.result (restricted v P) (generators v s hs P)
      (generated v s hs P) (predicate v P) (P.dec v.D.first) (P.stable v.D.first)
      ⟨v.D.first,P.r.refl _⟩ (P.exists_other hp v.D.first) (nontrivial v s hs P ht))

theorem quotient_gens (ht : Service.trivial (P.kernel s)) :
    (result v s hs P hp hc).gens = ((P.domain (faithful v s hs P ht)).piece s hs).gens := by
  rw [result,dite_eq_left ht]
  rfl

theorem kernel_gens (ht : ¬Service.trivial (P.kernel s)) :
    (result v s hs P hp hc).gens =
      (v.D.elevate s hs (@Stable.result (restricted v P) (generators v s hs P)
        (generated v s hs P) (predicate v P) (P.dec v.D.first) (P.stable v.D.first)
        ⟨v.D.first,P.r.refl _⟩ (P.exists_other hp v.D.first) (nontrivial v s hs P ht))).gens := by
  rw [result,dite_eq_right ht]

end GI.RAM.First.Atom.Route.Coarse
