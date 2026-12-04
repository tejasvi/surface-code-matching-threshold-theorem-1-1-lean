module

public import QEC.Circuit.FaultFacts

@[expose] public section

/-!
# From the per-outcome facts to the facts about the abstract circuit

For an outcome `f` of `circ d T B` whose item satisfies `faultOK`, the signature `σ(f)` corresponds to `sigList`
(`sig_card`), so `|σ(f)| ≤ 2`, a logical flip only with `|σ(f)| = 1`, every changed detector lies within distance 3
of the outcome, and the rows of the ends of its edge are as in Lemma 2.1(c,d).
-/

namespace QEC.Circ

open Finset

theorem sigList_nodup (d T : ℕ) (B : Basis) (it : Item) : (sigList d T B it).Nodup := by
  cases it with
  | inr ρ s c lk o =>
    simp only [sigList]
    rw [List.nodup_flatMap]
    refine ⟨fun δ _ => ?_, ?_⟩
    · apply List.Nodup.filterMap _ (by decide : ([0, 1] : List ℕ).Nodup)
      intro a b x ha hb
      simp only [Option.mem_def] at ha hb
      split_ifs at ha hb <;> simp only [Option.some.injEq, reduceCtorEq] at ha hb
      rw [← ha, Prod.mk.injEq] at hb
      exact hb.2.symm
    · apply List.Pairwise.imp _ offs6_nodup
      intro a b hab
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x h1 h2
      simp only [List.mem_filterMap] at h1 h2
      obtain ⟨j1, _, h1⟩ := h1
      obtain ⟨j2, _, h2⟩ := h2
      split_ifs at h1 h2 <;> simp only [Option.some.injEq, reduceCtorEq] at h1 h2
      rw [← h1, Prod.mk.injEq] at h2
      exact hab h2.1.symm
  | fin q =>
    simp only [sigList]
    apply List.Nodup.filterMap _ diag4_nodup
    intro a b x ha hb
    simp only [Option.mem_def] at ha hb
    split_ifs at ha hb <;> simp only [Option.some.injEq, reduceCtorEq] at ha hb
    rw [← ha, Prod.mk.injEq] at hb
    exact hb.1.symm

/-- The lattice position and layer of a detector. -/
def Det.pos {d T : ℕ} {B : Basis} (u : Det d T B) : Pos := u.1.1.pos

/-- The layer of a detector. -/
def Det.lay {d T : ℕ} {B : Basis} (u : Det d T B) : ℕ := u.1.2

theorem Det.sec {d T : ℕ} {B : Basis} (u : Det d T B) : surf d u.pos = B.sec := u.2

theorem Det.lay_le {d T : ℕ} {B : Basis} (u : Det d T B) : u.lay ≤ T := Nat.lt_succ_iff.mp u.1.2.2

theorem Det.ext' {d T : ℕ} {B : Basis} {u w : Det d T B} (h1 : u.pos = w.pos) (h2 : u.lay = w.lay) : u = w :=
  Subtype.ext (Prod.ext (Pt.pos_inj h1) (Fin.ext h2))

theorem mem_sigOf {d T : ℕ} {B : Basis} (f : Σ ℓ : Loc d T, Out ℓ) (u : Det d T B) :
    u ∈ sigOf B f.1 f.2 ↔ flipsI d T B (desc f) u.pos u.lay = true := by
  simp only [sigOf, Finset.mem_filter, Finset.mem_univ, true_and, flips_desc]
  rfl

/-- The signature of an in-round outcome in terms of `sigList`. -/
theorem mem_sigOf_inr {d T : ℕ} {B : Basis} (f : Σ ℓ : Loc d T, Out ℓ) {ρ s : ℕ} {c : Pos} {lk : LocKind} {o : ℕ}
    (hf : desc f = .inr ρ s c lk o) (hρ : ρ < T) (u : Det d T B) :
    u ∈ sigOf B f.1 f.2 ↔ (u.pos - c, u.lay - ρ) ∈ sigList d T B (desc f) ∧ ρ ≤ u.lay := by
  rw [mem_sigOf, hf]
  constructor
  · intro h
    obtain ⟨hn, hl⟩ := flips_inr_supp (surf d) B T ρ s hρ c lk o u.pos u.sec u.lay u.lay_le h
    refine ⟨?_, by omega⟩
    simp only [sigList, List.mem_flatMap, List.mem_filterMap]
    refine ⟨u.pos - c, mem_offs6.mpr (by unfold near at hn; simp only [Prod.fst_sub, Prod.snd_sub]; omega),
      u.lay - ρ, by simp; omega, ?_⟩
    rw [if_pos]
    rw [add_sub_cancel, show ρ + (u.lay - ρ) = u.lay by omega]
    exact ⟨h, u.sec⟩
  · rintro ⟨hx, hle⟩
    have := mem_sigList_inr hx
    simp only [add_sub_cancel, show ρ + (u.lay - ρ) = u.lay by omega] at this
    exact this.2.2.1

theorem desc_inr_valid {d T : ℕ} (f : Σ ℓ : Loc d T, Out ℓ) {ρ s : ℕ} {c : Pos} {lk : LocKind} {o : ℕ}
    (hf : desc f = .inr ρ s c lk o) :
    ρ < T ∧ s < 8 ∧ locAt (surf d) ρ s c = some lk ∧ o < lk.nOut := by
  obtain ⟨ℓ, o'⟩ := f
  cases ℓ with
  | inl x =>
    simp only [desc, Item.inr.injEq] at hf
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf
    subst h1 h2 h3 h4 h5
    refine ⟨x.1.1.2, x.1.2.1.2, ?_, o'.2⟩
    simp only [Loc.kind]
    exact (Option.some_get _).symm
  | inr q => simp [desc] at hf

theorem desc_fin_valid {d T : ℕ} (f : Σ ℓ : Loc d T, Out ℓ) {q : Pos} (hf : desc f = .fin q) :
    surf d q = .data := by
  obtain ⟨ℓ, o'⟩ := f
  cases ℓ with
  | inl x => simp [desc] at hf
  | inr q' =>
    simp only [desc, Item.fin.injEq] at hf
    subst hf
    exact q'.2

theorem nPar_eq_true {L : Layout} {q p : Pos} (h : nPar L (fun x => decide (x = q)) p = true) :
    ∃ δ ∈ diag4, p = q + δ := by
  obtain ⟨k, hk, -, hq⟩ := nPar_true h
  simp only [decide_eq_true_eq] at hq
  refine ⟨-dZ k, ?_, by rw [← hq]; abel⟩
  interval_cases k <;> simp [dZ, diag4]

/-- The signature of a final measurement error in terms of `sigList`. -/
theorem mem_sigOf_fin {d T : ℕ} {B : Basis} (f : Σ ℓ : Loc d T, Out ℓ) {q : Pos} (hf : desc f = .fin q)
    (hT : 1 ≤ T) (u : Det d T B) :
    u ∈ sigOf B f.1 f.2 ↔ (u.pos - q, 0) ∈ sigList d T B (desc f) ∧ u.lay = T := by
  rw [mem_sigOf, hf]
  simp only [flipsI]
  rw [detFlipFin_eq _ T hT q u.pos u.lay u.lay_le]
  constructor
  · intro h
    split_ifs at h with hl
    obtain ⟨δ, hδ, hp⟩ := nPar_eq_true h
    refine ⟨?_, hl⟩
    simp only [sigList, List.mem_filterMap]
    refine ⟨δ, hδ, ?_⟩
    rw [if_pos]
    · rw [hp]; simp
    · refine ⟨?_, by rw [← hp]; exact u.sec⟩
      simp only [flipsI]
      rw [detFlipFin_eq _ T hT q _ T le_rfl, if_pos rfl, ← hp]
      exact h
  · rintro ⟨hx, hl⟩
    have := mem_sigList_fin hx
    simp only [add_sub_cancel] at this
    rw [if_pos hl]
    have h2 := this.2.2.1
    simp only [flipsI] at h2
    rw [detFlipFin_eq _ T hT q _ T le_rfl, if_pos rfl] at h2
    exact h2

/-- The base layer of an item (its round, or `T` for a final measurement error). -/
def Item.base (T : ℕ) : Item → ℕ
  | .inr ρ _ _ _ _ => ρ
  | .fin _ => T

/-- A detector from a sector point and a layer. -/
def toDet (d T : ℕ) (B : Basis) (p : Pos) (l : ℕ) (hp : surf d p = B.sec) (hl : l ≤ T) : Det d T B :=
  ⟨(toPt d p (surf_box (by rw [hp]; cases B <;> decide)), ⟨l, by omega⟩), by rw [toPt_pos]; exact hp⟩

theorem toDet_pos (d T : ℕ) (B : Basis) (p : Pos) (l : ℕ) (hp hl) : (toDet d T B p l hp hl).pos = p := by
  simp only [toDet, Det.pos]
  exact toPt_pos _ _ _

theorem toDet_lay (d T : ℕ) (B : Basis) (p : Pos) (l : ℕ) (hp hl) : (toDet d T B p l hp hl).lay = l := rfl

/-- Unified description of the signature. -/
theorem mem_sigOf_gen {d T : ℕ} {B : Basis} (hT : 1 ≤ T) (f : Σ ℓ : Loc d T, Out ℓ) (u : Det d T B) :
    u ∈ sigOf B f.1 f.2 ↔ (u.pos - (desc f).pt, u.lay - (desc f).base T) ∈ sigList d T B (desc f) ∧
      (desc f).base T ≤ u.lay := by
  cases hf : desc f with
  | inr ρ s c lk o =>
    have := mem_sigOf_inr f hf (desc_inr_valid f hf).1 u
    rw [hf] at this
    simpa [Item.pt, Item.base] using this
  | fin q =>
    have := mem_sigOf_fin f hf hT u
    rw [hf] at this
    rw [this]
    simp only [Item.pt, Item.base]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2, Nat.sub_self]
      exact ⟨h1, le_rfl⟩
    · rintro ⟨h1, h2⟩
      have hle := u.lay_le
      have h3 : u.lay = T := by omega
      rw [h3, Nat.sub_self] at h1
      exact ⟨h1, h3⟩

theorem sigList_entry {d T : ℕ} {B : Basis} (f : Σ ℓ : Loc d T, Out ℓ) {x : Pos × ℕ}
    (hx : x ∈ sigList d T B (desc f)) :
    surf d ((desc f).pt + x.1) = B.sec ∧ (desc f).base T + x.2 ≤ T := by
  cases hf : desc f with
  | inr ρ s c lk o =>
    rw [hf] at hx
    have h1 := mem_sigList_inr hx
    have h2 := (desc_inr_valid f hf).1
    exact ⟨h1.2.2.2, by simp only [Item.base]; omega⟩
  | fin q =>
    rw [hf] at hx
    have h1 := mem_sigList_fin hx
    exact ⟨h1.2.2.2, by simp only [Item.base]; omega⟩

/-- **The size of the signature** is the length of `sigList`. -/
theorem sig_card {d T : ℕ} {B : Basis} (hT : 1 ≤ T) (f : Σ ℓ : Loc d T, Out ℓ) :
    (sigOf B f.1 f.2).card = (sigList d T B (desc f)).length := by
  classical
  rw [← List.toFinset_card_of_nodup (sigList_nodup d T B (desc f))]
  apply Finset.card_bij (fun u _ => (u.pos - (desc f).pt, u.lay - (desc f).base T))
  · intro u hu
    exact List.mem_toFinset.mpr ((mem_sigOf_gen hT f u).mp hu).1
  · intro u hu w hw h
    have h1 := ((mem_sigOf_gen hT f u).mp hu).2
    have h2 := ((mem_sigOf_gen hT f w).mp hw).2
    simp only [Prod.mk.injEq, sub_left_inj] at h
    exact Det.ext' h.1 (by omega)
  · intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨hs, hl⟩ := sigList_entry f hx
    refine ⟨toDet d T B _ _ hs hl, ?_, ?_⟩
    · rw [mem_sigOf_gen hT f, toDet_pos, toDet_lay, add_sub_cancel_left, Nat.add_sub_cancel_left]
      exact ⟨hx, by omega⟩
    · rw [toDet_pos, toDet_lay, add_sub_cancel_left, Nat.add_sub_cancel_left]

theorem mem_offs3_iff {δ : Pos} : δ ∈ offs3 ↔ (-3 ≤ δ.1 ∧ δ.1 ≤ 3 ∧ -3 ≤ δ.2 ∧ δ.2 ≤ 3) := by
  refine ⟨mem_offs3, fun h => ?_⟩
  unfold offs3
  rw [List.mem_flatMap]
  refine ⟨(δ.1 + 3).toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨(δ.2 + 3).toNat, List.mem_range.mpr (by omega), ?_⟩
  have h1 : (((δ.1 + 3).toNat : ℕ) : ℤ) = δ.1 + 3 := Int.toNat_of_nonneg (by omega)
  have h2 : (((δ.2 + 3).toNat : ℕ) : ℤ) = δ.2 + 3 := Int.toNat_of_nonneg (by omega)
  ext
  · simp only [h1]; ring
  · simp only [h2]; ring

variable {d T : ℕ} {B : Basis}

theorem card_le_two_of (hT : 1 ≤ T) (f : Σ ℓ : Loc d T, Out ℓ) (h : faultOK d T B (desc f)) :
    (sigOf B f.1 f.2).card ≤ 2 := by
  rw [sig_card hT]; exact h.1

theorem card_one_of_lg (hT : 1 ≤ T) (f : Σ ℓ : Loc d T, Out ℓ) (h : faultOK d T B (desc f))
    (hl : lgOf B f.1 f.2 = true) : (sigOf B f.1 f.2).card = 1 := by
  rw [sig_card hT]; rw [lgOf_desc] at hl; exact h.2.1 hl

/-- **Support**: the changed detectors of an outcome lie within distance 3 of it, in its base layer or the next. -/
theorem supp_of (hT : 1 ≤ T) (f : Σ ℓ : Loc d T, Out ℓ) (h : faultOK d T B (desc f)) (u : Det d T B)
    (hu : u ∈ sigOf B f.1 f.2) :
    near (desc f).pt 3 u.pos ∧ (desc f).base T ≤ u.lay ∧ u.lay ≤ (desc f).base T + 1 := by
  obtain ⟨hx, hb⟩ := (mem_sigOf_gen hT f u).mp hu
  have h3 := h.2.2.1 _ hx
  simp only [Prod.fst_sub, Prod.snd_sub] at h3
  refine ⟨by unfold near; omega, hb, ?_⟩
  cases hf : desc f with
  | inr ρ s c lk o =>
    rw [hf] at hx
    have := (mem_sigList_inr hx).2.1
    simp only [Item.base, hf] at hb this ⊢
    omega
  | fin q =>
    rw [hf] at hx
    have := (mem_sigList_fin hx).2.1
    simp only [Item.base, hf] at hb this ⊢
    omega

/-- **Localization**: an outcome changing `v` has its item in `itemsNear` of `v`. -/
theorem desc_mem_itemsNear (hT : 1 ≤ T) (f : Σ ℓ : Loc d T, Out ℓ) (h : faultOK d T B (desc f)) (v : Det d T B)
    (hv : v ∈ sigOf B f.1 f.2) : desc f ∈ itemsNear d T v.pos v.lay := by
  obtain ⟨hn, hb1, hb2⟩ := supp_of hT f h v hv
  unfold itemsNear
  cases hf : desc f with
  | inr ρ s c lk o =>
    obtain ⟨hρ, hs, hloc, ho⟩ := desc_inr_valid f hf
    simp only [hf, Item.pt, Item.base] at hn hb1 hb2
    apply List.mem_append_left
    rw [List.mem_flatMap]
    refine ⟨ρ, ?_, ?_⟩
    · unfold roundsNear
      have hle := v.lay_le
      rcases Nat.eq_or_lt_of_le hb1 with h1 | h1
      · rw [List.mem_append]; right; rw [if_pos (by omega)]; simp [h1]
      · rw [List.mem_append]; left; rw [if_pos (by omega)]; simp; omega
    · unfold blk
      rw [List.mem_flatMap]
      refine ⟨s, List.mem_range.mpr hs, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨c - v.pos, mem_offs3_iff.mpr (by unfold near at hn; simp only [Prod.fst_sub, Prod.snd_sub]; omega), ?_⟩
      rw [add_sub_cancel]
      exact mem_itemsAt.mpr ⟨lk, o, hloc, ho, rfl⟩
  | fin q =>
    have hq := desc_fin_valid f hf
    simp only [hf, Item.pt, Item.base] at hn hb1 hb2
    have hlay : v.lay = T := by have := v.lay_le; omega
    obtain ⟨hx, -⟩ := (mem_sigOf_gen hT f v).mp hv
    rw [hf] at hx
    have hδ := (mem_sigList_fin hx).1
    simp only [Item.pt] at hδ
    apply List.mem_append_right
    unfold finPart
    rw [if_pos hlay, List.mem_filterMap]
    refine ⟨-(v.pos - q), ?_, ?_⟩
    · simp only [diag4, List.mem_cons, List.not_mem_nil, or_false] at hδ ⊢
      rcases hδ with h | h | h | h <;> rw [h] <;> simp
    · rw [show v.pos + -(v.pos - q) = q by abel, if_pos hq]

/-! ## The edge encoding and the keys -/

theorem edge_spec (hT : 1 ≤ T) (hall : ∀ g : Σ ℓ : Loc d T, Out ℓ, faultOK d T B (desc g)) (ℓ : Loc d T)
    (o : Out ℓ) :
    (∀ v, v ∈ sigOf B ℓ o ↔ ∃ e, edgeOf (sigOf B ℓ o) (lgOf B ℓ o) = some e ∧ Vx.det v ∈ e) ∧
    (lgOf B ℓ o = true ↔ ∃ e, edgeOf (sigOf B ℓ o) (lgOf B ℓ o) = some e ∧ Vx.b1 ∈ e) ∧
    (∀ e, edgeOf (sigOf B ℓ o) (lgOf B ℓ o) = some e → ¬ e.IsDiag) ∧
    edgeOf (sigOf B ℓ o) (lgOf B ℓ o) ≠ some s(Vx.b1, Vx.b2) :=
  edgeOf_spec _ _ (card_le_two_of hT ⟨ℓ, o⟩ (hall _)) (card_one_of_lg hT ⟨ℓ, o⟩ (hall _))

theorem edgeEnc_circ (hT : 1 ≤ T) (hall : ∀ g : Σ ℓ : Loc d T, Out ℓ, faultOK d T B (desc g)) :
    EdgeEnc (circ d T B) :=
  ⟨fun ℓ o v => (edge_spec hT hall ℓ o).1 v, fun ℓ o e he => (edge_spec hT hall ℓ o).2.2.1 e he⟩

theorem othersI_mem {f : Σ ℓ : Loc d T, Out ℓ} (hT : 1 ≤ T) (v : Det d T B) {x : Pos × ℤ}
    (hx : x ∈ othersI d T B v.pos v.lay (desc f)) :
    ∃ u ∈ sigOf B f.1 f.2, u ≠ v ∧ relDet v.pos v.lay u = x := by
  cases hf : desc f with
  | inr ρ s c lk o =>
    have hρ := (desc_inr_valid f hf).1
    rw [hf] at hx
    simp only [othersI, List.mem_flatMap, List.mem_filterMap] at hx
    obtain ⟨δ, -, j, hj, hx⟩ := hx
    split_ifs at hx with hc
    simp only [Option.some.injEq] at hx
    subst hx
    have hj1 : j ≤ 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    refine ⟨toDet d T B (c + δ) (ρ + j) hc.2.1 (by omega), ?_, ?_, ?_⟩
    · rw [mem_sigOf, toDet_pos, toDet_lay, hf]; exact hc.1
    · intro he
      apply hc.2.2
      rw [← he, toDet_pos, toDet_lay]
      exact ⟨rfl, rfl⟩
    · simp only [relDet, Det.pos] at *
      rw [show (toDet d T B (c + δ) (ρ + j) hc.2.1 _).1.1.pos = c + δ from toDet_pos _ _ _ _ _ _ _]
      rfl
  | fin q =>
    rw [hf] at hx
    simp only [othersI, List.mem_filterMap] at hx
    obtain ⟨δ, -, hx⟩ := hx
    split_ifs at hx with hc
    simp only [Option.some.injEq] at hx
    subst hx
    refine ⟨toDet d T B (q + δ) T hc.2.1 le_rfl, ?_, ?_, ?_⟩
    · rw [mem_sigOf, toDet_pos, toDet_lay, hf]; exact hc.1
    · intro he
      apply hc.2.2
      rw [← he, toDet_pos, toDet_lay]
      exact ⟨rfl, rfl⟩
    · simp only [relDet, Det.pos] at *
      rw [show (toDet d T B (q + δ) T hc.2.1 _).1.1.pos = q + δ from toDet_pos _ _ _ _ _ _ _]
      rfl

theorem mem_othersI {f : Σ ℓ : Loc d T, Out ℓ} (hT : 1 ≤ T) (h : faultOK d T B (desc f)) (v : Det d T B)
    (u : Det d T B) (hu : u ∈ sigOf B f.1 f.2) (hne : u ≠ v) :
    relDet v.pos v.lay u ∈ othersI d T B v.pos v.lay (desc f) := by
  obtain ⟨hn, hb1, hb2⟩ := supp_of hT f h u hu
  have hfl : flipsI d T B (desc f) u.pos u.lay = true := (mem_sigOf f u).mp hu
  have hne' : ¬ (u.pos = v.pos ∧ u.lay = v.lay) := fun hh => hne (Det.ext' hh.1 hh.2)
  cases hf : desc f with
  | inr ρ s c lk o =>
    rw [hf] at hfl
    simp only [hf, Item.pt, Item.base] at hn hb1 hb2
    simp only [othersI, List.mem_flatMap, List.mem_filterMap]
    refine ⟨u.pos - c, mem_offs3_iff.mpr (by unfold near at hn; simp only [Prod.fst_sub, Prod.snd_sub]; omega),
      u.lay - ρ, by simp; omega, ?_⟩
    rw [add_sub_cancel, show ρ + (u.lay - ρ) = u.lay by omega, if_pos ⟨hfl, u.sec, hne'⟩]
    rfl
  | fin q =>
    rw [hf] at hfl
    simp only [hf, Item.pt, Item.base] at hn hb1 hb2
    have hlay : u.lay = T := by have := u.lay_le; omega
    obtain ⟨hx, -⟩ := (mem_sigOf_gen hT f u).mp hu
    rw [hf] at hx
    have hδ := (mem_sigList_fin hx).1
    simp only [Item.pt] at hδ
    simp only [othersI, List.mem_filterMap]
    refine ⟨u.pos - q, hδ, ?_⟩
    have hfl' : flipsI d T B (.fin q) u.pos T = true := by have := hfl; rwa [hlay] at this
    have hne'' : ¬ (u.pos = v.pos ∧ T = v.lay) := by have := hne'; rwa [hlay] at this
    rw [add_sub_cancel, if_pos ⟨hfl', u.sec, hne''⟩]
    simp only [relDet, Det.pos, Det.lay] at hlay ⊢
    rw [hlay]

theorem othersI_nodup (m : Pos) (r : ℕ) (it : Item) : (othersI d T B m r it).Nodup := by
  cases it with
  | inr ρ s c lk o =>
    simp only [othersI]
    rw [List.nodup_flatMap]
    refine ⟨fun δ _ => ?_, ?_⟩
    · apply List.Nodup.filterMap _ (by decide : ([0, 1] : List ℕ).Nodup)
      intro a b x ha hb
      simp only [Option.mem_def] at ha hb
      split_ifs at ha hb <;> simp only [Option.some.injEq, reduceCtorEq] at ha hb
      rw [← ha, Prod.mk.injEq] at hb
      have := hb.2
      push_cast at this
      omega
    · apply List.Pairwise.imp _ offs3_nodup
      intro a b hab
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x h1 h2
      simp only [List.mem_filterMap] at h1 h2
      obtain ⟨j1, _, h1⟩ := h1
      obtain ⟨j2, _, h2⟩ := h2
      split_ifs at h1 h2 <;> simp only [Option.some.injEq, reduceCtorEq] at h1 h2
      rw [← h1, Prod.mk.injEq] at h2
      apply hab
      have := h2.1
      have e : c + b = c + a := by
        have := congrArg (· + m) this
        simpa using this
      exact (add_left_cancel e).symm
  | fin q =>
    simp only [othersI]
    apply List.Nodup.filterMap _ diag4_nodup
    intro a b x ha hb
    simp only [Option.mem_def] at ha hb
    split_ifs at ha hb <;> simp only [Option.some.injEq, reduceCtorEq] at ha hb
    rw [← ha, Prod.mk.injEq] at hb
    have := hb.1
    have e : q + b = q + a := by
      have := congrArg (· + m) this
      simpa using this
    exact (add_left_cancel e).symm

theorem list_eq_singleton {α : Type*} {l : List α} {a : α} (hnd : l.Nodup) (ha : a ∈ l) (hall : ∀ x ∈ l, x = a) :
    l = [a] := by
  have hrep : l = List.replicate l.length a := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  have hlen : l.length ≤ 1 := by
    rw [hrep] at hnd
    by_contra h
    push_neg at h
    exact absurd (List.nodup_replicate.mp hnd) (by omega)
  have hpos : 0 < l.length := List.length_pos_of_mem ha
  rw [hrep, show l.length = 1 by omega]
  rfl

/-- **The key of an outcome hitting `v` is the code of the other end of its edge.** -/
theorem key_eq (hT : 1 ≤ T) (hall : ∀ g : Σ ℓ : Loc d T, Out ℓ, faultOK d T B (desc g))
    (f : Σ ℓ : Loc d T, Out ℓ) (v : Det d T B) (hv : v ∈ (circ d T B).sig f.1 f.2) :
    keyI d T B v.pos v.lay (desc f) = encV v.pos v.lay ((circ d T B).other v f) := by
  classical
  have hE := edgeEnc_circ hT hall
  have hcard := card_le_two_of hT f (hall f)
  have hedge := (circ d T B).edge_eq_other hE hv
  have hsp := edge_spec hT hall f.1 f.2
  have hv' : v ∈ sigOf B f.1 f.2 := hv
  have hed : edgeOf (sigOf B f.1 f.2) (lgOf B f.1 f.2) = some s(Vx.det v, (circ d T B).other v f) := hedge
  set w := (circ d T B).other v f with hw
  unfold keyI
  rw [← lgOf_desc]
  by_cases hsing : (sigOf B f.1 f.2).card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsing
    have hav : a = v := by rw [ha] at hv'; exact (Finset.mem_singleton.mp hv').symm
    subst hav
    have hnil : othersI d T B a.pos a.lay (desc f) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨u, hu, hne, -⟩ := othersI_mem hT a hx
      rw [ha] at hu
      exact hne (Finset.mem_singleton.mp hu)
    rw [hnil]
    have hnot_det : ∀ u : Det d T B, w ≠ Vx.det u := by
      intro u hu
      have : u ∈ sigOf B f.1 f.2 := (hsp.1 u).mpr ⟨_, hed, by rw [hu]; exact Sym2.mem_mk_right _ _⟩
      rw [ha] at this
      have hua := Finset.mem_singleton.mp this
      subst hua
      exact hsp.2.2.1 _ hed (by rw [hu]; exact Sym2.mk_isDiag_iff.mpr rfl)
    cases hl : lgOf B f.1 f.2 with
    | true =>
      have hb1 : Vx.b1 ∈ s(Vx.det a, w) := by
        obtain ⟨e, he, hb⟩ := hsp.2.1.mp hl
        rw [hed] at he
        cases he
        exact hb
      rcases Sym2.mem_iff.mp hb1 with h | h
      · cases h
      · rw [← h]; rfl
    | false =>
      have hnb1 : Vx.b1 ∉ s(Vx.det a, w) := fun hb => by
        have := hsp.2.1.mpr ⟨_, hed, hb⟩
        rw [hl] at this
        cases this
      cases hwv : w with
      | det u => exact absurd hwv (hnot_det u)
      | b1 => exact absurd (by rw [hwv]; exact Sym2.mem_mk_right _ _) hnb1
      | b2 => rfl
  · have hc2 : (sigOf B f.1 f.2).card = 2 := by
      have := Finset.card_pos.mpr ⟨v, hv'⟩
      omega
    have hl : lgOf B f.1 f.2 = false := by
      cases hl : lgOf B f.1 f.2
      · rfl
      · exact absurd (card_one_of_lg hT f (hall f) hl) hsing
    obtain ⟨u, hu, huv⟩ : ∃ u ∈ sigOf B f.1 f.2, u ≠ v := by
      by_contra hcon
      push_neg at hcon
      have : sigOf B f.1 f.2 ⊆ {v} := fun x hx => Finset.mem_singleton.mpr (hcon x hx)
      have := Finset.card_le_card this
      simp at this
      omega
    have hwu : w = Vx.det u := by
      have hm : Vx.det u ∈ s(Vx.det v, w) := by
        obtain ⟨e, he, hm⟩ := (hsp.1 u).mp hu
        rw [hed] at he
        cases he
        exact hm
      rcases Sym2.mem_iff.mp hm with h | h
      · exact absurd (Vx.det.inj h) huv
      · exact h.symm
    have hlist : othersI d T B v.pos v.lay (desc f) = [relDet v.pos v.lay u] := by
      apply list_eq_singleton (othersI_nodup _ _ _) (mem_othersI hT (hall f) v u hu huv)
      intro x hx
      obtain ⟨u', hu', hne', hx'⟩ := othersI_mem hT v hx
      rw [← hx']
      congr 1
      by_contra hne
      have hsub : ({v, u, u'} : Finset (Det d T B)) ⊆ sigOf B f.1 f.2 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm huv, Ne.symm hne']),
        Finset.card_pair (Ne.symm hne)] at h3
      omega
    rw [hlist, hl, hwu]
    rfl

end QEC.Circ
