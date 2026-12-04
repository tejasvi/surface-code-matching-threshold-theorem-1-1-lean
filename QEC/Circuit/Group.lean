module

public import QEC.Circuit.Check

@[expose] public section

/-!
# Grouping by keys

`groupList l` merges the pairs `(k, w)` of `l` with equal keys, adding the weights (`gadd`). The multiset of its
weights is the multiset, over the distinct keys `k` of `l`, of the total weight of `k` (`groupList_weights`). For a
finite set `S` with keys and weights, the same multiset is obtained by grouping `S` along any function that
induces the same partition as the keys (`group_finset_eq`).
-/

namespace QEC.Circ

open Finset

variable {K : Type*} [DecidableEq K]

/-- Total weight of key `k` in `l`. -/
def sumFor (l : List (K × ℕ)) (k : K) : ℕ := ((l.filter (fun kw => kw.1 = k)).map Prod.snd).sum

/-- Add weight `w` to key `k`. -/
def gadd (k : K) (w : ℕ) : List (K × ℕ) → List (K × ℕ)
  | [] => [(k, w)]
  | (k', w') :: rest => if k' = k then (k', w' + w) :: rest else (k', w') :: gadd k w rest

/-- Group a list of weighted keys. -/
def groupList (l : List (K × ℕ)) : List (K × ℕ) := l.foldl (fun acc kw => gadd kw.1 kw.2 acc) []

theorem sumFor_nil (k : K) : sumFor ([] : List (K × ℕ)) k = 0 := rfl

theorem sumFor_cons (kw : K × ℕ) (l : List (K × ℕ)) (k : K) :
    sumFor (kw :: l) k = (if kw.1 = k then kw.2 else 0) + sumFor l k := by
  unfold sumFor
  by_cases h : kw.1 = k <;> simp [List.filter_cons, h]

theorem sumFor_append (l₁ l₂ : List (K × ℕ)) (k : K) : sumFor (l₁ ++ l₂) k = sumFor l₁ k + sumFor l₂ k := by
  unfold sumFor
  simp [List.filter_append]

theorem gadd_spec (k : K) (w : ℕ) :
    ∀ acc : List (K × ℕ), (acc.map Prod.fst).Nodup →
      ((gadd k w acc).map Prod.fst).Nodup ∧
      (∀ k', sumFor (gadd k w acc) k' = sumFor acc k' + if k = k' then w else 0) ∧
      (∀ k', k' ∈ (gadd k w acc).map Prod.fst ↔ k' ∈ acc.map Prod.fst ∨ k' = k)
  | [], _ => by
    refine ⟨by simp [gadd], fun k' => ?_, fun k' => ?_⟩
    · simp [gadd, sumFor_cons, sumFor_nil]
    · simp [gadd]
  | (k₀, w₀) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases h : k₀ = k
    · subst h
      refine ⟨?_, fun k' => ?_, fun k' => ?_⟩
      · simp only [gadd, if_true, List.map_cons, List.nodup_cons]
        exact hnd
      · simp only [gadd, if_true, sumFor_cons]
        split_ifs <;> omega
      · simp only [gadd, if_true, List.map_cons, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl h
    · obtain ⟨ih1, ih2, ih3⟩ := gadd_spec k w rest hnd.2
      refine ⟨?_, fun k' => ?_, fun k' => ?_⟩
      · simp only [gadd, h, if_false, List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih1⟩
        rcases (ih3 k₀).mp hm with hm | hm
        · exact hnd.1 hm
        · exact h hm
      · simp only [gadd, h, if_false, sumFor_cons, ih2]
        omega
      · simp only [gadd, h, if_false, List.map_cons, List.mem_cons, ih3]
        tauto

theorem foldl_gadd_spec :
    ∀ (l acc : List (K × ℕ)), (acc.map Prod.fst).Nodup →
      ((l.foldl (fun acc kw => gadd kw.1 kw.2 acc) acc).map Prod.fst).Nodup ∧
      (∀ k', sumFor (l.foldl (fun acc kw => gadd kw.1 kw.2 acc) acc) k' = sumFor acc k' + sumFor l k') ∧
      (∀ k', k' ∈ (l.foldl (fun acc kw => gadd kw.1 kw.2 acc) acc).map Prod.fst ↔
        k' ∈ acc.map Prod.fst ∨ k' ∈ l.map Prod.fst)
  | [], acc, hnd => ⟨hnd, fun k' => by simp [sumFor_nil], fun k' => by simp⟩
  | kw :: l, acc, hnd => by
    obtain ⟨a1, a2, a3⟩ := gadd_spec kw.1 kw.2 acc hnd
    obtain ⟨b1, b2, b3⟩ := foldl_gadd_spec l _ a1
    refine ⟨b1, fun k' => ?_, fun k' => ?_⟩
    · simp only [List.foldl_cons, b2, a2, sumFor_cons]
      split_ifs <;> omega
    · simp only [List.foldl_cons, b3, a3, List.map_cons, List.mem_cons]
      tauto

/-- For a list with distinct keys, the weights are the totals of the keys. -/
theorem weights_of_nodup :
    ∀ g : List (K × ℕ), (g.map Prod.fst).Nodup →
      ((g.map Prod.snd : List ℕ) : Multiset ℕ) = (g.map Prod.fst).toFinset.val.map (fun k => sumFor g k)
  | [], _ => by simp
  | (k, w) :: g, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := weights_of_nodup g hnd.2
    have hk : k ∉ (g.map Prod.fst).toFinset := by simpa using hnd.1
    simp only [List.map_cons, List.toFinset_cons, Finset.insert_val_of_notMem hk, Multiset.map_cons,
      ← Multiset.cons_coe, sumFor_cons, if_true]
    have h0 : sumFor g k = 0 := by
      unfold sumFor
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro kw hkw h
        exact hnd.1 (List.mem_map.mpr ⟨kw, hkw, by simpa using h⟩)
    rw [h0, add_zero, ih]
    congr 1
    apply Multiset.map_congr rfl
    intro k' hk'
    have : k ≠ k' := fun h => hk (h ▸ (Finset.mem_val.mp hk'))
    simp [this]

/-- **Grouping.** The weights of `groupList l` are the totals of the distinct keys of `l`. -/
theorem groupList_weights (l : List (K × ℕ)) :
    (((groupList l).map Prod.snd : List ℕ) : Multiset ℕ) = (l.map Prod.fst).toFinset.val.map (fun k => sumFor l k) := by
  obtain ⟨h1, h2, h3⟩ := foldl_gadd_spec l [] (by simp)
  unfold groupList
  rw [weights_of_nodup _ h1]
  have hset : ((l.foldl (fun acc kw => gadd kw.1 kw.2 acc) []).map Prod.fst).toFinset = (l.map Prod.fst).toFinset := by
    ext k
    simp only [List.mem_toFinset, h3]
    simp
  rw [hset]
  apply Multiset.map_congr rfl
  intro k _
  rw [h2, sumFor_nil, zero_add]

/-- Totals of keys from a finite set: if `l` lists the pairs `(key a, w a)`, `a ∈ S`, then its key totals are the sums
over the fibres of `key`. -/
theorem sumFor_of_finset {α : Type*} (S : Finset α) (key : α → K) (w : α → ℕ) (l : List (K × ℕ))
    (hl : (l : Multiset (K × ℕ)) = S.val.map (fun a => (key a, w a))) (k : K) :
    sumFor l k = ∑ a ∈ S.filter (fun a => key a = k), w a := by
  unfold sumFor
  have h1 : (((l.filter (fun kw => kw.1 = k)).map Prod.snd : List ℕ) : Multiset ℕ) =
      (S.filter (fun a => key a = k)).val.map w := by
    rw [← Multiset.map_coe, ← Multiset.filter_coe, hl, Multiset.filter_map, Multiset.map_map]
    rfl
  rw [← Multiset.sum_coe, h1]
  rfl

end QEC.Circ
