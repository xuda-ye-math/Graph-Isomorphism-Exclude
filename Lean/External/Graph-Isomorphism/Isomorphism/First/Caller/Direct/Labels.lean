module

public import Isomorphism.First.Caller.Direct.Interface

@[expose] public section

/-!
# Wire format for a labelled direct section

The label record gives the faithful degree, the two label dimensions,
the local splitting policy, the parent word and the active mask.
Every extension generator is represented by its first projection and
its point action, in the exact order used by the joint construction.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.Tables
open GI.Faithful (Numbered)

def modeCode {P : Type} [Group P] {n m d u : ℕ}
    {ρ : RightAction P (Fin n)} {σ : RightAction P (Fin m)} {p : Layer ρ σ}
    {A : Finset (Fin n)} : Label.Active p A d u → ℕ
  | .standard (.listed _) => 0
  | .standard (.natural _) => 1
  | .letters _ _ => 2
  | .mixed _ => 3

variable {G : Type} [Group G] {d p a : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (x : Tables.Residual R t 10) (F : Fixed.First (Fixed.task x).image)
    (ha : ¬ IsMulCommutative F.U) (z : (sectionData x F ha).Labels)

def labelColumns :=
  let E := (sectionData x F ha).extension
  E.gens.map fun u => (x.scope.base.action (E.first u).val,z.points.toPerm u)

def labelHeader :=
  Codec.nat.put p ++ (Codec.nat.put z.n ++ (Codec.nat.put z.m ++
    (Codec.nat.put (modeCode z.labels.mode) ++
      ((Codec.nat.vector z.n).put (fun i => (z.layer.parent i).val) ++
        List.ofFn (fun i => decide (i ∈ z.active))))))

def labelWord :=
  labelHeader x F ha z ++
    (Tables.Packet.columnCodec p z.n).list.put (labelColumns x F ha z)

def labelInput := Codec.nat.put d ++ factorOutput (Fixed.task x) F x.restricted

structure Labeler (r : Rates) (aut : AutFamily a) where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {d : ℕ} (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst)
      (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10),
    x.Valid → ∀ (F : Fixed.First (Fixed.task x).image) (ha : ¬ IsMulCommutative F.U)
      (s : State), First.high k s →
      let z := labels r hd (aut d hd) x F ha
      RunsTo (program k) (s.set 0 (labelInput x F)) (s.set 0 (labelWord x F ha z))
        (A k * (span (w.firstBase h hf) (w.firstTable h hf) + setup r hd (aut d hd) x F ha)^b)

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
