module

public import GIMachine.Quartic.Affine.Descent.Recursion
public import GIMachine.Enumeration.Affine.Descent.Certificates
public import GIMachine.Enumeration.Affine.Descent.Machine
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIMachine.Enumeration.Affine.Descent.Width
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# The descent certificate follows the actual recursion tree
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.RAM.First.Quartic.LabelStack

variable {i : ℕ} (D : ∀ d, Procedures d i)

section

variable {d p m N : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (hd : 5 ≤ d)

set_option maxHeartbeats 550000 in
theorem enumerationRecursion (M : GI.Vector.Affine.Frame.{0,0,0} p P d) (x : Job M)
    (h : M.Envelope i N) (hn : 0 < M.dimension) (u : M.G →* Perm m) (v : View M u) :
    let z : Positive i := ⟨⟨d,hd,N,p,P,M,m,u,v,x,h⟩,hn⟩
    let r := (D d).run x h hn
    EnumerationCert D z r.reply r.nodes := by
  induction M,x,h,hn using Procedures.run.induct (p := p) (P := P) (s := N) (D d) with
  | case1 M x h hn z hi he =>
    unfold z at he
    rw [Procedures.run]
    dsimp only
    rw [he]
    let leaf : Leaf i := ⟨⟨⟨d,hd,N,p,P,M,m,u,v,x,h⟩,hn⟩,hi.down⟩
    exact leaf.enumerationCert D he
  | case2 M x h hn z C he first hu empty ih =>
    unfold z at he
    rw [Procedures.run]
    dsimp only
    rw [he]
    simp only
    split
    · let w : Upper i := ⟨⟨⟨d,hd,N,p,P,M,m,u,v,x,h⟩,hn⟩,C⟩
      exact w.enumerationNo D he first.reply hu (ih u (v.upper C)) empty
    · rename_i hh
      cases hu.symm.trans hh
  | case3 M x h hn z C he first b hu hb up down =>
    unfold z at he
    rw [Procedures.run]
    dsimp only
    rw [he]
    simp only
    split
    · rename_i hh
      cases hu.symm.trans hh
    · rename_i b' hb'
      cases Option.some.inj (hu.symm.trans hb')
      let hl := first.reply.short b hu
      let w : Residual i := ⟨⟨⟨⟨d,hd,N,p,P,M,m,u,v,x,h⟩,hn⟩,C⟩,b,hb,hl⟩
      let second := (D d).run (x.residual C b hb) (h.lower C b.generators hl) C.lower_pos
      exact w.enumerationYes D he first.reply hu second.reply (up u (v.upper C))
        (down (u.comp (listGroup b.generators).subtype) (v.lower C b.generators))

end

theorem Positive.enumerationTrace (z : Positive i) :
    Trace (enumerationProgram D z.d z.enumerationCap) (width z.enumerationCap) (fresh z.input) (z.result D) [] (moves z.enumerationCap) :=
  Trace.raise (enumerationRecursion D z.hd z.M z.x z.h z.hn z.u z.view) (z.moves_bound_enumeration D)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
