import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3602 : (
¬ (let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 6, 9, 13, 14} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel)
) := by
  let R : Finset (Fin 4 → Bool) := Finset.univ.filter (fun p =>
    ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
      ({1, 2, 6, 9, 13, 14} : Finset Nat) ↔ (0 : Nat) = 1))
  let x : Fin 4 → Bool := ![true, false, false, false]
  let c : (Fin 4 → Bool) → ZMod 2 := fun p =>
    if (∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
        ({0, 4, 5} : Finset Nat) then 1 else 0
  have hx : x ∉ R := by decide +revert
  intro h
  apply hx
  change _ = R at h
  rw [← h]
  apply (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ x).2
  refine ⟨Finset.mem_univ _, c, ?_, ?_⟩
  · clear h hx
    decide +revert
  · clear h hx
    decide +revert
