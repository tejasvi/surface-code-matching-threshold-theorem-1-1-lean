module

public import QEC.Circuit.Thm11Circ

@[expose] public section

/-! Combining chunked checks. -/

namespace QEC.Circ

theorem all_of_chunks {α : Type*} (p : α → Bool) (n : ℕ) :
    ∀ (K : ℕ) (l : List α), l.length ≤ n * K → (∀ k < K, ((l.drop (n * k)).take n).all p = true) →
      l.all p = true
  | 0, l, hl, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [this]
  | K + 1, l, hl, h => by
    rw [← List.take_append_drop n l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ?_⟩
    apply all_of_chunks p n K (l.drop n)
    · simp only [List.length_drop]
      rw [Nat.mul_succ] at hl
      omega
    · intro k hk
      have := h (k + 1) (by omega)
      rwa [List.drop_drop, show n + n * k = n * (k + 1) by ring]

theorem all_flatMap' {α β : Type*} (p : β → Bool) (f : α → List β) (l : List α) :
    (l.flatMap f).all p = l.all (fun a => (f a).all p) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.all_append, ih]

end QEC.Circ
