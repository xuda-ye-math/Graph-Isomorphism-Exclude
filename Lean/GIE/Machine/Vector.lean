module

public import GIE.Machine.Collect
public import GIMachine.First.Matrix.Vector

@[expose] public section

/-! # Length-prefixed arrays of callable results -/

namespace GIE.Machine

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels

universe u
variable {ι : Type u} {d m : ι → ℕ} {k : ℕ} {x y w : ι → Bits}

theorem Routine.prepend (h : Routine (k+1) d x y) (a : Transform x w) :
    Routine k d x (fun i => w i ++ y i) :=
  (h.call w a (Transform.refl x)).post (fun _ b => (readPair b).1.append (readPair b).2)

theorem Routine.fin (hm : Count x m) {f : ∀ i, Fin (m i) → Bits}
    (h : Routine (k+2) (fun z : Positions m => d z.1) (indexed x m)
      (fun z => f z.1 z.2)) :
    Routine k d x (fun i => (List.finRange (m i)).flatMap (f i)) := by
  let l i := List.finRange (m i)
  let e (z : Entries l) : Positions m := ⟨z.1,(l z.1).get z.2⟩
  have eq (z : Entries l) : (e z).2.val = z.2.val := by simp [e,l]
  exact Routine.flatMap (l := l) (f := f)
    (fun u b => (hm u b).congr fun _ => List.length_finRange.symm)
    ((h.pull e).pre (fun _ b => b.congr fun i => by simp only [Function.comp_apply,indexed,eq]; rfl))

theorem encode_fin {A : Type} {n : ℕ} (c : Codec A) (f : Fin n → A) :
    (c.vector n).put f =
      Codec.nat.put n ++ (List.finRange n).flatMap (fun j => c.put (f j)) := by
  rw [GI.RAM.First.Matrix.vector_bits,List.ofFn_eq_map,List.flatMap_def]

theorem Routine.vector {A : ι → Type} (c : ∀ i, Codec (A i)) (v : ∀ i, Fin (m i) → A i)
    (hm : Count x m)
    (h : Routine (k+3) (fun z : Positions m => d z.1) (indexed x m)
      (fun z => (c z.1).put (v z.1 z.2))) :
    Routine k d x (fun i => ((c i).vector (m i)).put (v i)) := by
  apply Routine.congr _ fun i => (encode_fin (c i) (v i)).symm
  exact (Routine.fin (f := fun i j => (c i).put (v i j)) hm h).prepend
    (fun e a => (hm e a).put)

end GIE.Machine
