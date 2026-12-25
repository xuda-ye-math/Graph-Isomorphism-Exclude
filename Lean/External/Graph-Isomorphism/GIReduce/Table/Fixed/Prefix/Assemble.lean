module

public import GIReduce.Table.Fixed.Prefix.Prepare
public import GIReduce.Table.Fixed.Represented.Table

@[expose] public section

/-!
# Running the lower series and the quotient solver on one presentation

The lifted prefix starts at the kernel of the original block action.
After its last step the upper solver receives arbitrary actions of the
same acting group and the same packet, with the lifted radical in the
kernel. The enlarged presentation is used only inside this traversal.
-/

namespace GI.Tables.Fixed.Prefix

open GI.Faithful GI.Bound GI.Tables.Fixed.Cost

variable {G H : Type} [Group G] [Group H] {d s k a : ℕ}
    {y : ImageTask d k} {R : Numbered d s G} {t : Tables.Input G} {r : Rates}
    (D : Projection d s y.b H y.P) (S : Scope R H)
    (hd : 5 ≤ d) (aut : Simple.ExceptionalAut d a) (M : Merge r d)

def assemble (t : Tables.Input G) (P : Prepared y a) :
    At D R (rates r a) t (Node.bot y) :=
  P.tree.run D S t (by omega) (M.widen (fee r a)) (upper D S r t hd aut P.z)

variable (P : Prepared y a) (f : Replies R (rates r a) t)

theorem assemble_sound (hm : M.Correct) :
    Sound t f (assemble D S hd aut M t P) :=
  P.tree.sound D S t (by omega) (M.widen (fee r a)) (upper D S r t hd aut P.z) f
    (M.correct_widen _ hm) (upper_sound D S r t hd aut P.z f)

theorem assemble_short : Compressed t f (assemble D S hd aut M t P) :=
  P.tree.compressed D S t (by omega) (M.widen (fee r a)) (upper D S r t hd aut P.z) f
    (upper_compact D S r t hd aut P.z f)

theorem assemble_price {n : ℕ} (F : First y) (hf : IsMulCommutative F.U)
    (hm : M.Priced) (hN : y.N ≤ t.measure R) (hg : S.gens.length ≤ t.measure R ^ 3)
    (hh : y.b ^ 14 ≤ t.measure R ^ 4) (ρ : RightAction H (Fin n))
    (hk : (Node.bot y).group.comap D.project ≤ ρ.toPerm.ker)
    (c : Cells H n) (hpos : 1 ≤ n) (hn : n ≤ t.measure R ^ 4) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (assemble D S hd aut M t P ρ hk c)
      (bill R (rates r a) t (L R (rates r a) t ^ 61)) :=
  P.tree.within D S t (by omega) (M.widen (fee r a)) (upper D S r t hd aut P.z) f
    (M.priced_widen _ hm) P.z.solvable ((P.z.toState.small F hf).trans hh) (y.rows.trans hN)
    (upper_metered D S r t hd aut P.z f F hf hN hg) ρ hk c hpos hn hc

end GI.Tables.Fixed.Prefix
