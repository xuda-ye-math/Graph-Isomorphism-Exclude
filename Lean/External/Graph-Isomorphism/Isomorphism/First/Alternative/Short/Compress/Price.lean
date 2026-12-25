module

public import Isomorphism.First.Alternative.Short.Compress.Program
public import GIReduce.Bound.Ordinary.Units

@[expose] public section

/-!
# Charging the visible request to the original short intersection

The four lists are still unrestricted in length. The conversion units
cover the list and degree headers and two entire coset representatives.
-/

namespace GI.RAM.First.FourLists

open GI.Faithful

theorem bound {n : ℕ} (g l : List (Perm n)) (a b : GeneratorCoset (Perm n)) :
    (Payload.mk n (g,l,a,b)).encode.length + 1 ≤
      (g.length + l.length + (a.generators.length + b.generators.length + 2) +
        (n^2+1)) * (n+2)^2 := by
  have h (m : List (Perm n)) := (Codec.permutation n).list_length_le m (Payload.permBound n)
    (fun σ _ => Codec.permutation_length_le σ)
  simp only [Payload.encode,Payload.bodyCodec,Payload.cosetCodec,Codec.pair,Codec.via,
    List.length_append,Codec.nat_length]
  refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add (h g)
    (Nat.add_le_add (h l) (Nat.add_le_add
      (Nat.add_le_add (h a.generators) (Codec.permutation_length_le a.rep))
      (Nat.add_le_add (h b.generators) (Codec.permutation_length_le b.rep))))) _) _).trans ?_
  unfold Payload.permBound
  ring_nf
  omega

end GI.RAM.First.FourLists

namespace GI.Faithful.Short

open GI.RAM

theorem raw_units {d : ℕ} (r : Short d) : r.raw.encode.length + 1 ≤ r.conversionUnits := by
  have h := First.FourLists.bound (r.numbered.gens.map r.onSource) (r.relations.map r.onSource)
    (r.left.project r.onSource) (r.right.project r.onSource)
  simpa only [GeneratorCoset.project,List.length_map,raw,conversionUnits] using h

theorem raw_length {d : ℕ} (r : Short d) : r.raw.encode.length + 1 ≤ r.measure^16 :=
  r.raw_units.trans r.conversionUnits_bound

theorem compress_measure :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k d (r : Short d) (s : State),
      (∀ i, 32+k ≤ i → s.reg i = []) →
      RunsTo (P k) (s.set 0 r.raw.encode) (s.set 0 r.internal.payload.encode)
        (A*r.measure^b) := by
  obtain ⟨P,A,b,H⟩ := compress_uniform
  refine ⟨P,A,16*b,fun k d r s hh => (H k d r s hh).mono ?_⟩
  rw [pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.raw_length _)

end GI.Faithful.Short
