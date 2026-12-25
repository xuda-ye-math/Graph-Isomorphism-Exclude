module

public import Isomorphism.Quartic.Affine.Advance.Steps
public import Isomorphism.Quartic.Affine.Induced.Padding
public import GIMachine.Quartic.Affine.Seed.Input
public import GIMachine.Quartic.Affine.Advance.Arithmetic

@[expose] public section

/-!
# Reading the perfect-layer branch

The supplied section lies in the adjoint frame. Its point numbering
and ambient generators are those of the original frame, so no adjoint
matrix table is needed to recognize its permutation quotient.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace PerfectCase

variable {k a : ℕ}

def factor (z : PerfectCase k) := z.L.w.label 1
def small (z : PerfectCase k) (a : ℕ) := z.L.w.order z.factor ≤ Job.Seed.cap z.d a

def natural (z : PerfectCase k) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) (h : ¬z.small a) :=
  z.L.w.recognize z.factor (z.L.w.large_order z.factor (H z.d) (lt_of_not_ge h))

def kept (z : PerfectCase k) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) (h : ¬z.small a) :=
  z.d+2+Nat.clog 2 z.N ≤ ((z.natural H h).n / 5)^2

def adjointView (z : PerfectCase k) : Descent.View z.M.adjointFrame z.u :=
  ⟨z.toLeaf.view.e,z.toLeaf.view.points,z.toLeaf.view.action⟩

variable {α β : Type} {Γ : Context α} {Δ : Context β}

structure Given (Γ : Context α) (a : ℕ) (e : α → PerfectCase k) : Prop where
  data : Data Γ (fun i => (e i).u) (fun i => (e i).x)
  parameter : Num Γ (fun i => (e i).d)
  cutoff : Num Γ (fun i => (e i).d+2+Nat.clog 2 (e i).N)
  cap : Num Γ (fun i => Job.Seed.cap (e i).d a)
  gens : PermList Γ (fun i => (e i).K.gens.map (e i).u)
  seed : Seed.Input Γ (M := fun i => (e i).M.adjointFrame)
    (fun i => (e i).u) (fun i => (e i).M.adjointJob) (fun i => (e i).L.w)

namespace Given

variable {e : α → PerfectCase k}

theorem read (a : ℕ) (hx : Word Γ (fun i => (e i).argument))
    (hd : Num Γ (fun i => (e i).d))
    (hw : Num Γ (fun i => GI.Quartic.workScale (e i).d)) : Given Γ a e := by
  unfold PerfectCase.argument at hx
  obtain ⟨hk,hx⟩ := Fields.split hx
  obtain ⟨hl,hi⟩ := Fields.split hx
  unfold Descent.Problem.input at hi
  obtain ⟨hn,ht⟩ := Labels.readNat hi
  have h := Data.read ht
  have hc := Induced.visible_capacity k hw hn
  have hl' : Word Γ (fun i => Driver.frame (Principal.gens (e i).u (e i).L.w.lower) ++
      (Driver.frame (Principal.gens (e i).u (e i).L.w.upper) ++
        (Codec.permutation (e i).m).put ((e i).u (e i).L.w.seed))) :=
    (hl.drop (Num.const _ 2)).congr fun _ => rfl
  obtain ⟨lo,r⟩ := Fields.split hl'
  obtain ⟨up,seed⟩ := Fields.split r
  exact ⟨h,hd,(hd.add (Num.const _ 2)).add (Cap.log_num hn),
    Grade.exceptional (fun i => (e i).toLeaf) a hc hd,hk,
    ⟨fun i => ⟨(e i).adjointView⟩,h.degree,h.perms,lo,up,seed⟩⟩

theorem reindex (h : Given Γ a e) (f : β → α) :
    Given (Γ.reindex f) a (fun z => e (f z)) :=
  ⟨h.data.reindex f,h.parameter.reindex f,h.cutoff.reindex f,h.cap.reindex f,
    h.gens.reindex f,h.seed.reindex f⟩

end Given
end PerfectCase
end GI.RAM.First.Quartic.Inflation.Affine.Principal
