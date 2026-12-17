import Target
import Mathlib

namespace SerradillaOrbit

variable {S : Set ℕ} {L p g k : ℕ} {upper members later : List ℕ}

def IsClosed (U : Set ℕ) : Prop := ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U

def Swap (U : Set ℕ) (m b : ℕ) : Set ℕ := (U \ {m}) ∪ {b}

theorem gap_swap {U : Set ℕ} {m b : ℕ} (hm : m ∈ U) (hb : b ∉ U) :
    serradillaGaps (Swap U m b) = insert m (serradillaGaps U \ {b}) := by
  ext n
  by_cases hnm : n = m
  · subst n
    have hmb : m ≠ b := fun he => hb (he ▸ hm)
    simp [serradillaGaps, Swap, hmb]
  · by_cases hnb : n = b
    · subst n
      simp [serradillaGaps, Swap, hnm]
    · simp [serradillaGaps, Swap, hnm, hnb]

theorem gap_swap_finite_and_card {U : Set ℕ} {m b : ℕ}
    (h : (serradillaGaps U).Finite) (hm : m ∈ U) (hb : b ∉ U) :
    (serradillaGaps (Swap U m b)).Finite ∧
      (serradillaGaps (Swap U m b)).ncard = (serradillaGaps U).ncard := by
  rw [gap_swap hm hb]
  have hmem : b ∈ serradillaGaps U := hb
  have hnot : m ∉ serradillaGaps U \ {b} := fun hh => hh.1 hm
  have hf : (serradillaGaps U \ {b}).Finite := h.sdiff
  refine ⟨hf.insert m, ?_⟩
  rw [Set.ncard_insert_of_notMem hnot hf]
  exact Set.ncard_sdiff_singleton_add_one hmem h

theorem remove_min_closed {U : Set ℕ} {m : ℕ} (hU : IsClosed U)
    (hm : IsLeast (serradillaPositiveMembers U) m) : IsClosed (U \ {m}) := by
  intro x hx y hy
  refine ⟨hU _ hx.1 _ hy.1, ?_⟩
  have hxne : x ≠ m := hx.2
  have hyne : y ≠ m := hy.2
  change x + y ≠ m
  intro he
  rcases eq_or_ne x 0 with rfl | hx0
  · exact hyne (by simpa using he)
  rcases eq_or_ne y 0 with rfl | hy0
  · exact hxne (by simpa using he)
  have hmx := hm.2 (show x ∈ serradillaPositiveMembers U from ⟨Nat.pos_of_ne_zero hx0, hx.1⟩)
  omega

theorem swap_closed_iff {U : Set ℕ} {m b : ℕ} {upper : Set ℕ}
    (hU : IsClosed U) (hm : IsLeast (serradillaPositiveMembers U) m) (hmb : m < b)
    (hu : ∀ a, a ∈ upper ↔ b < a ∧ a ∉ U) :
    IsClosed (Swap U m b) ↔
      2 * b ∉ upper ∧ ∀ a ∈ upper, a - b ∉ U \ {m} := by
  have hmp : 0 < m := hm.1.1
  have hbp : 0 < b := hmp.trans hmb
  have hmemb : b ∈ Swap U m b := Or.inr rfl
  have hfar (a : ℕ) (ha : b < a) : a ∈ Swap U m b ↔ a ∉ upper := by
    rw [hu]
    by_cases hs : a ∈ U
    · exact iff_of_true (Or.inl ⟨hs, (hmb.trans ha).ne.symm⟩) (fun ht => ht.2 hs)
    · constructor
      · rintro (h | h)
        · exact (hs h.1).elim
        · exact (ha.ne h.symm).elim
      · exact fun hn => (hn ⟨ha, hs⟩).elim
  constructor
  · intro hs
    refine ⟨(hfar _ (by omega)).mp (by simpa [two_mul] using hs b hmemb b hmemb), ?_⟩
    intro a ha hsab
    have hab := (hu a).mp ha |>.1
    have hsum : b + (a - b) ∈ Swap U m b := hs b hmemb _ (Or.inl hsab)
    have hv : b + (a - b) = a := by omega
    exact (hfar a hab).mp (hv ▸ hsum) ha
  · rintro ⟨hsquare, hsum⟩
    have mixed (x : ℕ) (hx : x ∈ U \ {m}) : b + x ∈ Swap U m b := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simpa using hmemb
      have hbx : b < b + x := by omega
      apply (hfar _ hbx).mpr
      intro hu'
      apply hsum (b + x) hu'
      simpa using hx
    intro x hx y hy
    rcases hx with hx | (hx : x = b) <;> rcases hy with hy | (hy : y = b)
    · exact Or.inl (remove_min_closed hU hm _ hx _ hy)
    · rw [hy, Nat.add_comm]
      exact mixed x hx
    · rw [hx]
      exact mixed y hy
    · rw [hx, hy]
      apply (hfar _ (by omega)).mpr
      simpa [two_mul] using hsquare

theorem swap_numerical_iff {U : Set ℕ} {m b : ℕ} {upper : Set ℕ}
    (hU : serradillaIsNumericalSemigroup U)
    (hm : IsLeast (serradillaPositiveMembers U) m) (hmb : m < b) (hb : b ∉ U)
    (hu : ∀ a, a ∈ upper ↔ b < a ∧ a ∉ U) :
    serradillaIsNumericalSemigroup (Swap U m b) ↔
      2 * b ∉ upper ∧ ∀ a ∈ upper, a - b ∉ U \ {m} := by
  have hzero : 0 ∈ Swap U m b := Or.inl ⟨hU.1, (hm.1.1 : 0 < m).ne⟩
  have hfin := (gap_swap_finite_and_card hU.2.2 hm.1.2 hb).1
  have hiff := swap_closed_iff hU.2.1 hm hmb hu
  exact ⟨fun h => hiff.mp h.2.1, fun h => ⟨hzero, hiff.mpr h, hfin⟩⟩

open Finset


private lemma lt_pairwise_of_sorted {l : List ℕ} (h : l.Pairwise (· ≤ ·))
    (hn : l.Nodup) : l.Pairwise (· < ·) := by
  rw [List.pairwise_iff_get] at h ⊢
  intro i j hij
  exact lt_of_le_of_ne (h i j hij) fun he => hij.ne ((List.nodup_iff_injective_get.mp hn) he)

private lemma gt_pairwise_of_sorted {l : List ℕ} (h : l.Pairwise (· ≥ ·))
    (hn : l.Nodup) : l.Pairwise (· > ·) := by
  rw [List.pairwise_iff_get] at h ⊢
  intro i j hij
  exact lt_of_le_of_ne (h i j hij) fun he => hij.ne ((List.nodup_iff_injective_get.mp hn) he.symm)

theorem members_sorted (S : Set ℕ) (L : ℕ) :
    (serradillaInitialMembers S L).Pairwise (· < ·) := by
  classical
  unfold serradillaInitialMembers
  exact lt_pairwise_of_sorted (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)

theorem mem_members (S : Set ℕ) (L a : ℕ) :
    a ∈ serradillaInitialMembers S L ↔ (0 < a ∧ a ≤ L) ∧ a ∈ S := by
  classical
  simp only [serradillaInitialMembers, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc]
  rw [show 1 ≤ a ↔ 0 < a by omega]

theorem gaps_sorted {S : Set ℕ} (h : (serradillaGaps S).Finite) :
    (serradillaInitialGaps S h).Pairwise (· > ·) := by
  unfold serradillaInitialGaps
  exact gt_pairwise_of_sorted (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)

theorem mem_gaps {S : Set ℕ} (h : (serradillaGaps S).Finite) (a : ℕ) :
    a ∈ serradillaInitialGaps S h ↔ a ∉ S := by
  simp [serradillaInitialGaps, Set.Finite.mem_toFinset, serradillaGaps]

theorem gaps_length {S : Set ℕ} (h : (serradillaGaps S).Finite) :
    (serradillaInitialGaps S h).length = (serradillaGaps S).ncard := by
  rw [Set.ncard_eq_toFinset_card _ h]
  simp [serradillaInitialGaps]

theorem high_count {S : Set ℕ} (h : (serradillaGaps S).Finite) (hzero : 0 ∈ S) (L : ℕ) :
    ((serradillaInitialGaps S h).filter (fun n => L < n)).length + L =
      (serradillaGaps S).ncard + (serradillaInitialMembers S L).length := by
  classical
  let low := (Finset.Icc 1 L).filter (· ∉ S)
  let high := h.toFinset.filter (L < ·)
  have hlow : (h.toFinset.filter (fun n => ¬ L < n)) = low := by
    ext a
    simp only [low, Finset.mem_filter, Finset.mem_Icc, Set.Finite.mem_toFinset,
      serradillaGaps, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hg, hn⟩
      exact ⟨⟨by by_contra! ha; exact hg (by simpa [show a = 0 by omega] using hzero),
        by omega⟩, hg⟩
    · rintro ⟨⟨_, hle⟩, hg⟩
      exact ⟨hg, not_lt_of_ge hle⟩
  have hi := Finset.card_filter_add_card_filter_not (s := h.toFinset) (L < ·)
  rw [hlow] at hi
  have hj := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 L) (· ∈ S)
  have hI : (Finset.Icc 1 L).card = L := by simp
  rw [hI] at hj
  have hh : ((serradillaInitialGaps S h).filter (fun n => L < n)).length = high.card := by
    let l := (serradillaInitialGaps S h).filter (fun n => L < n)
    have hn : l.Nodup := (Finset.sort_nodup h.toFinset (· ≥ ·)).filter _
    have hs : l.toFinset = high := by
      ext a
      simp [l, high, serradillaInitialGaps]
    rw [← List.toFinset_card_of_nodup hn, hs]
  rw [hh, Set.ncard_eq_toFinset_card _ h]
  simp only [serradillaInitialMembers, Finset.length_sort]
  change high.card + low.card = h.toFinset.card at hi
  change ((Finset.Icc 1 L).filter (· ∈ S)).card + low.card = L at hj
  omega

private theorem high_take {l : List ℕ} {L p : ℕ}
    (hs : l.Pairwise (· > ·))
    (hcount : p ≤ (l.filter (fun n => L < n)).length) :
    ∀ a ∈ l.take p, L < a := by
  classical
  intro a ha
  obtain ⟨i, hi, hei⟩ := List.mem_take_iff_getElem.mp ha
  have hil : i < l.length := (lt_min_iff.mp hi).2
  have hip : i < p := (lt_min_iff.mp hi).1
  by_contra! hnot
  have hsubset : (l.filter (fun n => L < n)).toFinset ⊆ (l.take i).toFinset := by
    intro x hx
    rcases List.mem_filter.mp (List.mem_toFinset.mp hx) with ⟨hx, hxhigh⟩
    obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hx
    apply List.mem_toFinset.mpr
    apply List.mem_take_iff_getElem.mpr
    have hlt : j < i := by
      by_contra! hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · have hhx : L < x := of_decide_eq_true hxhigh
        have eq : x = a := hej.symm.trans hei
        omega
      · have hh := hs.rel_get_of_lt
          (show (⟨i, hil⟩ : Fin l.length) < ⟨j, hj⟩ from hlt)
        change l[j] < l[i] at hh
        simp only [hej, hei] at hh
        have hhx : L < x := of_decide_eq_true hxhigh
        omega
    exact ⟨j, lt_min hlt hj, hej⟩
  have hnodup : (l.filter (fun n => L < n)).Nodup :=
    (hs.imp (fun h : _ > _ => h.ne.symm)).filter _
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  have hsmall : (l.take i).toFinset.card ≤ i :=
    (List.toFinset_card_le _).trans (by simp)
  omega

theorem upper_later_eq_high {l : List ℕ} {L p : ℕ}
    (hs : l.Pairwise (· > ·))
    (hcount : p ≤ (l.filter (fun n => L < n)).length) :
    l.take p ++ (l.drop p).filter (fun n => L < n) = l.filter (fun n => L < n) := by
  have hh : (l.take p).filter (fun n => L < n) = l.take p :=
    List.filter_eq_self.mpr (fun a ha => decide_eq_true (high_take hs hcount a ha))
  conv_rhs => rw [← List.take_append_drop p l, List.filter_append, hh]

def Stage (S : Set ℕ) (members later : List ℕ) (j : ℕ) : Set ℕ :=
  {x | (x ∈ S ∧ x ∉ members.take j) ∨ x ∈ later.take j}

structure Schedule (S : Set ℕ) (L p : ℕ) (upper members later : List ℕ) : Prop where
  zero : 0 ∈ S
  mem_members : ∀ a, a ∈ members ↔ (0 < a ∧ a ≤ L) ∧ a ∈ S
  members_sorted : members.Pairwise (· < ·)
  high_sorted : (upper ++ later).Pairwise (· > ·)
  mem_high : ∀ a, a ∈ upper ++ later ↔ L < a ∧ a ∉ S
  upper_length : upper.length = p
  length_eq : members.length = later.length

theorem initial_plan {S : Set ℕ} (h : (serradillaGaps S).Finite) (hzero : 0 ∈ S)
    {g k : ℕ} (hg : (serradillaGaps S).ncard = g) (hkg : 1 ≤ k ∧ k ≤ g)
    (hdom : serradillaNaturalDomain g k S) :
    let L := g - k + 1
    let gaps := serradillaInitialGaps S h
    let upper := gaps.take (k - 1)
    let members := serradillaInitialMembers S L
    let later := (gaps.drop (k - 1)).filter (fun n => L < n)
    0 < members.length ∧ Schedule S L (k - 1) upper members later := by
  dsimp only
  let L := g - k + 1
  let gaps := serradillaInitialGaps S h
  let members := serradillaInitialMembers S L
  let upper := gaps.take (k - 1)
  let later := (gaps.drop (k - 1)).filter (fun n => L < n)
  change 0 < members.length ∧ Schedule S L (k - 1) upper members later
  have hdecomp : L + (k - 1) = g := by dsimp [L]; omega
  obtain ⟨m, hm, hmL⟩ := hdom.2.2
  have hin : m ∈ members := (mem_members S L m).mpr ⟨⟨hm.1.1, by dsimp [L]; omega⟩, hm.1.2⟩
  have hpos : 0 < members.length := List.length_pos_of_mem hin
  have hcount := high_count h hzero L
  change (gaps.filter (fun n => L < n)).length + L = _ + members.length at hcount
  rw [hg] at hcount
  have hk : k - 1 ≤ (gaps.filter (fun n => L < n)).length := by omega
  have hjoin : upper ++ later = gaps.filter (fun n => L < n) :=
    upper_later_eq_high (gaps_sorted h) hk
  have hu : upper.length = k - 1 := by
    change (gaps.take (k - 1)).length = _
    rw [List.length_take, min_eq_left]
    change k - 1 ≤ (serradillaInitialGaps S h).length
    rw [gaps_length, hg]
    omega
  have hlength := congrArg List.length hjoin
  rw [List.length_append, hu] at hlength
  refine ⟨hpos, ⟨hzero, mem_members S L, members_sorted S L, ?_, ?_, hu, ?_⟩⟩
  · rw [hjoin]
    exact (gaps_sorted h).filter _
  · intro a
    rw [hjoin, List.mem_filter]
    change (a ∈ serradillaInitialGaps S h ∧ decide (L < a) = true) ↔ _
    rw [mem_gaps, decide_eq_true_eq, and_comm]
  · omega

lemma take_bound {l : List ℕ} {j x : ℕ} (hx : x ∈ l.take j) :
    ∃ i, ∃ hi : i < l.length, i < j ∧ l[i] = x := by
  obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp hx
  exact ⟨i, (lt_min_iff.mp hi).2, (lt_min_iff.mp hi).1, he⟩

lemma not_mem_own_prefix {l : List ℕ} (hn : l.Nodup) {j : ℕ} (hj : j < l.length) :
    l[j] ∉ l.take j := by
  intro hx
  obtain ⟨i, hi, hij, he⟩ := take_bound hx
  have heq : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ :=
    (List.nodup_iff_injective_get.mp hn) he
  exact hij.ne (congrArg Fin.val heq)


lemma Schedule.later_sorted (t : Schedule S L p upper members later) :
    later.Pairwise (· > ·) := (List.pairwise_append.mp t.high_sorted).2.1

lemma Schedule.high_of_upper (t : Schedule S L p upper members later) {a : ℕ}
    (ha : a ∈ upper) : L < a ∧ a ∉ S :=
  (t.mem_high a).mp (List.mem_append_left _ ha)

lemma Schedule.high_of_later (t : Schedule S L p upper members later) {a : ℕ}
    (ha : a ∈ later) : L < a ∧ a ∉ S :=
  (t.mem_high a).mp (List.mem_append_right _ ha)

lemma Schedule.upper_gt_later (t : Schedule S L p upper members later) {a b : ℕ}
    (ha : a ∈ upper) (hb : b ∈ later) : b < a :=
  (List.pairwise_append.mp t.high_sorted).2.2 a ha b hb

lemma Schedule.min_stage (t : Schedule S L p upper members later)
    {j : ℕ} (hj : j < members.length) :
    IsLeast (serradillaPositiveMembers (Stage S members later j)) members[j] := by
  have hm := (t.mem_members _).mp (List.getElem_mem hj)
  have hmnot := not_mem_own_prefix (t.members_sorted.imp (fun e => e.ne)) hj
  refine ⟨⟨hm.1.1, Or.inl ⟨hm.2, hmnot⟩⟩, ?_⟩
  intro x hx
  change 0 < x ∧ x ∈ Stage S members later j at hx
  by_contra! hlt
  rcases hx with ⟨hxpos, hx⟩
  rcases hx with hx | hx
  · have hxmem := (t.mem_members x).mpr ⟨⟨hxpos, hlt.le.trans hm.1.2⟩, hx.1⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hxmem
    have hij : i < j := by
      by_contra! hh
      rcases eq_or_lt_of_le hh with rfl | hgt
      · exact hlt.ne he.symm
      · have hh' := t.members_sorted.rel_get_of_lt
          (show (⟨j, hj⟩ : Fin members.length) < ⟨i, hi⟩ from hgt)
        change members[j] < members[i] at hh'
        exact (lt_asymm hlt) (he ▸ hh')
    exact hx.2 (List.mem_take_iff_getElem.mpr ⟨i, lt_min hij hi, he⟩)
  · have hh := t.high_of_later (List.mem_of_mem_take hx)
    omega

lemma Schedule.later_gap (t : Schedule S L p upper members later)
    {j : ℕ} (hj : j < later.length) : later[j] ∉ Stage S members later j := by
  have hb := t.high_of_later (List.getElem_mem hj)
  have hn := not_mem_own_prefix (t.later_sorted.imp (fun e => e.ne.symm)) hj
  exact fun h => h.elim (fun hl => hb.2 hl.1) hn

lemma Schedule.upper_gap_iff (t : Schedule S L p upper members later)
    {j : ℕ} (hj : j < later.length) (a : ℕ) :
    a ∈ upper ↔ later[j] < a ∧ a ∉ Stage S members later j := by
  have hb := t.high_of_later (List.getElem_mem hj)
  constructor
  · intro hau
    have hga := t.high_of_upper hau
    refine ⟨t.upper_gt_later hau (List.getElem_mem hj), ?_⟩
    intro hs
    rcases hs with hm | hmem
    · exact hga.2 hm.1
    · have ha := List.mem_of_mem_take hmem
      exact (lt_irrefl a) (t.upper_gt_later hau ha)
  · rintro ⟨hgt, hn⟩
    have haL : L < a := hb.1.trans hgt
    have haS : a ∉ S := by
      intro hs
      apply hn
      refine Or.inl ⟨hs, ?_⟩
      intro ha
      have hlo := (t.mem_members a).mp (List.mem_of_mem_take ha) |>.1.2
      omega
    rcases List.mem_append.mp ((t.mem_high a).mpr ⟨haL, haS⟩) with hau | hal
    · exact hau
    · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hal
      have hi' : i < j := by
        by_contra! hh
        rcases eq_or_lt_of_le hh with rfl | hlt
        · exact hgt.ne he
        · have hl := t.later_sorted.rel_get_of_lt
            (show (⟨j, hj⟩ : Fin later.length) < ⟨i, hi⟩ from hlt)
          change later[i] < later[j] at hl
          exact (lt_asymm hgt) (he ▸ hl)
      exact (hn (Or.inr (List.mem_take_iff_getElem.mpr ⟨i, lt_min hi' hi, he⟩))).elim

lemma stage_zero : Stage S members later 0 = S := by
  ext x
  simp [Stage]

lemma Schedule.stage_next (t : Schedule S L p upper members later)
    {j : ℕ} (hj : j < members.length) (hl : j < later.length) :
    Stage S members later (j + 1) = Swap (Stage S members later j) members[j] later[j] := by
  have hm := (t.mem_members _).mp (List.getElem_mem hj)
  have hb := t.high_of_later (List.getElem_mem hl)
  have hne : members[j] ≠ later[j] := (hm.1.2.trans_lt hb.1).ne
  have hmnot : members[j] ∉ later.take j := fun h =>
    (not_lt_of_ge hm.1.2) (t.high_of_later (List.mem_of_mem_take h)).1
  ext x
  change ((x ∈ S ∧ x ∉ members.take (j + 1)) ∨ x ∈ later.take (j + 1)) ↔
    (((x ∈ S ∧ x ∉ members.take j) ∨ x ∈ later.take j) ∧ x ≠ members[j]) ∨ x = later[j]
  rw [List.take_succ_eq_append_getElem hj, List.take_succ_eq_append_getElem hl]
  simp only [List.mem_append, List.mem_singleton]
  by_cases he : x = members[j]
  · subst x
    simp [hmnot, hne]
  · tauto

lemma Schedule.stage_finite_card (t : Schedule S L p upper members later)
    (hS : (serradillaGaps S).Finite) {j : ℕ} (hj : j ≤ members.length) :
    (serradillaGaps (Stage S members later j)).Finite ∧
      (serradillaGaps (Stage S members later j)).ncard = (serradillaGaps S).ncard := by
  induction j with
  | zero => simp [stage_zero, hS]
  | succ j ih =>
    have hm : j < members.length := hj
    have hl : j < later.length := t.length_eq ▸ hm
    have ha := ih (Nat.le_of_succ_le hj)
    rw [t.stage_next hm hl]
    obtain ⟨hfin, hcard⟩ := gap_swap_finite_and_card ha.1 (t.min_stage hm).1.2 (t.later_gap hl)
    exact ⟨hfin, hcard.trans ha.2⟩

lemma Schedule.stage_kth (t : Schedule S L (k - 1) upper members later) (hk : 1 ≤ k)
    {j : ℕ} (hj : j < later.length) :
    serradillaIsKthGap (Stage S members later j) k later[j] := by
  refine ⟨t.later_gap hj, ?_⟩
  have he : serradillaLargerGaps (Stage S members later j) later[j] = (↑upper.toFinset : Set ℕ) := by
    ext a
    exact (t.upper_gap_iff hj a).symm.trans List.mem_toFinset.symm
  have hn : upper.Nodup := (List.pairwise_append.mp t.high_sorted).1.imp (fun h => h.ne.symm)
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn, t.upper_length]
  omega

lemma Schedule.stage_step (t : Schedule S (g - k + 1) (k - 1) upper members later)
    (h : (serradillaGaps S).Finite) (hg : (serradillaGaps S).ncard = g)
    (hk : 1 ≤ k ∧ k ≤ g) {j : ℕ} (hj : j < members.length) :
    serradillaGapSwap g k (Stage S members later j) (Stage S members later (j + 1)) := by
  have hl : j < later.length := t.length_eq ▸ hj
  obtain ⟨hf, he⟩ := t.stage_finite_card h hj.le
  have hmL := ((t.mem_members _).mp (List.getElem_mem hj)).1.2
  exact ⟨hf, he.trans hg, hk.1, hk.2, members[j], later[j], t.min_stage hj,
    by omega, t.stage_kth hk.1 hl, t.stage_next hj hl⟩

lemma Schedule.stage_end (t : Schedule S L p upper members later) :
    Stage S members later members.length = {n | n ∉ Set.Icc 1 L ∧ n ∉ upper} := by
  ext a
  change ((a ∈ S ∧ a ∉ members.take members.length) ∨ a ∈ later.take members.length) ↔
    a ∉ Set.Icc 1 L ∧ a ∉ upper
  rw [List.take_length, List.take_of_length_le (by rw [t.length_eq])]
  rw [t.mem_members a]
  by_cases ha0 : a = 0
  · subst a
    have hn : 0 ∉ upper := fun h => Nat.not_lt_zero _ (t.high_of_upper h).1
    have hn' : 0 ∉ later := fun h => Nat.not_lt_zero _ (t.high_of_later h).1
    simp [t.zero, hn, hn']
  · by_cases haL : a ≤ L
    · have hn : a ∉ upper := fun h => (not_lt_of_ge haL) (t.high_of_upper h).1
      have hn' : a ∉ later := fun h => (not_lt_of_ge haL) (t.high_of_later h).1
      have ha1 : 1 ≤ a := by omega
      simp [Set.mem_Icc, haL, ha1, Nat.pos_of_ne_zero ha0, hn, hn']
    · have hnot := not_le.mp haL
      have hp := t.mem_high a
      rw [List.mem_append] at hp
      simp only [Set.mem_Icc, haL, and_false, not_false_eq_true, true_and, false_and]
      constructor
      · rintro (⟨haS, _⟩ | hal) hau
        · exact ((t.high_of_upper hau).2 haS).elim
        · exact (lt_irrefl a) (t.upper_gt_later hau hal)
      · intro hau
        by_cases haS : a ∈ S
        · exact Or.inl ⟨haS, trivial⟩
        · exact Or.inr ((hp.mpr ⟨hnot, haS⟩).resolve_left hau)

lemma Schedule.stage_end_no_step
    (t : Schedule S (g - k + 1) (k - 1) upper members later) (hk : k ≤ g) :
    ¬ ∃ next, serradillaGapSwap g k (Stage S members later members.length) next := by
  rw [t.stage_end]
  rintro ⟨_, _, _, _, _, m, _, hm, hmb, _, _⟩
  have hmem := hm.1.2
  exact hmem.1 ⟨hm.1.1, by omega⟩

private lemma kth_unique {U : Set ℕ} {k a b : ℕ} (h : (serradillaGaps U).Finite)
    (ha : serradillaIsKthGap U k a) (hb : serradillaIsKthGap U k b) : a = b := by
  have earlier (u v : ℕ) (huv : u < v) (hv : v ∈ serradillaGaps U) :
      (serradillaLargerGaps U v).ncard < (serradillaLargerGaps U u).ncard := by
    have hs : serradillaLargerGaps U v ⊆ serradillaLargerGaps U u :=
      fun _ hx => ⟨huv.trans hx.1, hx.2⟩
    have ht : v ∈ serradillaLargerGaps U u := ⟨huv, hv⟩
    have hs' : serradillaLargerGaps U v ⊂ serradillaLargerGaps U u :=
      ssubset_iff_subset_ne.mpr ⟨hs, fun he => (lt_irrefl v) (show v < v from (he.symm ▸ ht).1)⟩
    exact Set.ncard_lt_ncard hs' (h.subset fun _ hx => hx.2)
  have haCount := ha.2
  have hbCount := hb.2
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hl := earlier a b hlt hb.1
    omega
  · rfl
  · have hl := earlier b a hgt ha.1
    omega

private lemma step_unique {U V W : Set ℕ} {g k : ℕ}
    (hV : serradillaGapSwap g k U V) (hW : serradillaGapSwap g k U W) : V = W := by
  obtain ⟨hf, _, _, _, m, b, hm, _, hb, rfl⟩ := hV
  obtain ⟨_, _, _, _, m', b', hm', _, hb', rfl⟩ := hW
  rw [hm.unique hm', kth_unique hf hb hb']


private def ValidAt (S : Set ℕ) (upper members later : List ℕ) (j : Fin later.length) : Prop :=
  let b := later.get j
  2 * b ∉ upper ∧
    ∀ a ∈ upper,
      ¬ ((a - b ∈ S ∧ a - b ∉ members.take (j.val + 1)) ∨ a - b ∈ later.take j.val)

private lemma stage_closure_iff
    (t : Schedule S (g - k + 1) (k - 1) upper members later)
    (j : Fin later.length) (hU : serradillaIsNumericalSemigroup (Stage S members later j.val)) :
    serradillaIsNumericalSemigroup (Stage S members later (j.val + 1)) ↔
      ValidAt S upper members later j := by
  have hl : j.val < later.length := j.isLt
  have hm : j.val < members.length := t.length_eq.symm ▸ hl
  let m := members[j.val]
  let b := later[j.val]
  have hmL := ((t.mem_members _).mp (List.getElem_mem hm)).1.2
  have hbL := (t.high_of_later (List.getElem_mem hl)).1
  have hmb : m < b := hmL.trans_lt hbL
  have hno : m ∉ later.take j.val := fun h =>
    (not_lt_of_ge hmL) (t.high_of_later (List.mem_of_mem_take h)).1
  have hmem (x : ℕ) : x ∈ Stage S members later j.val \ {m} ↔
      (x ∈ S ∧ x ∉ members.take (j.val + 1)) ∨ x ∈ later.take j.val := by
    change (((x ∈ S ∧ x ∉ members.take j.val) ∨ x ∈ later.take j.val) ∧ x ≠ m) ↔ _
    rw [List.take_succ_eq_append_getElem hm]
    simp only [List.mem_append, List.mem_singleton]
    by_cases hx : x = m
    · subst x
      simp [hno, m]
    · change x ≠ members[j.val] at hx
      change (((_ ∧ _) ∨ _) ∧ x ≠ members[j.val]) ↔ _
      simp [hx]
  rw [t.stage_next hm hl]
  rw [swap_numerical_iff hU (t.min_stage hm) hmb (t.later_gap hl)
    (t.upper_gap_iff hl)]
  change _ ↔ ValidAt S upper members later j
  change (2 * b ∉ upper ∧ ∀ a ∈ upper, a - b ∉ Stage S members later j.val \ {m}) ↔ _
  unfold ValidAt
  change _ ↔ 2 * b ∉ upper ∧ ∀ a ∈ upper,
    ¬ ((a - b ∈ S ∧ a - b ∉ members.take (j.val + 1)) ∨ a - b ∈ later.take j.val)
  simp only [hmem]

private lemma all_states_canonical
    (t : Schedule S (g - k + 1) (k - 1) upper members later)
    (hS : (serradillaGaps S).Finite) (hg : (serradillaGaps S).ncard = g)
    (hk : 1 ≤ k ∧ k ≤ g) {orbit : ℕ → Set ℕ} {steps : ℕ}
    (h0 : orbit 0 = S)
    (hstep : ∀ j < steps, serradillaGapSwap g k (orbit j) (orbit (j + 1))) :
    ∀ j ≤ steps, j ≤ members.length → orbit j = Stage S members later j := by
  intro j
  induction j with
  | zero =>
    intro _ _
    exact h0.trans stage_zero.symm
  | succ j ih =>
    intro hj hm
    have he := ih (Nat.le_of_succ_le hj) (Nat.le_of_succ_le hm)
    have ho := hstep j (show j < steps from hj)
    rw [he] at ho
    exact step_unique ho (t.stage_step hS hg hk (show j < members.length from hm))

theorem complete_iff
    (t : Schedule S (g - k + 1) (k - 1) upper members later)
    (hS : serradillaIsNumericalSemigroup S) (hg : (serradillaGaps S).ncard = g)
    (hk : 1 ≤ k ∧ k ≤ g) (steps : ℕ) (last : Set ℕ) :
    serradillaCompleteOrbit g k S steps last ↔
      serradillaFiniteTests S upper members later ∧
        steps = members.length ∧ last = {n | n ∉ Set.Icc 1 (g - k + 1) ∧ n ∉ upper} := by
  constructor
  · rintro ⟨orbit, h0, hstep, hnum, hlast, hterminal⟩
    have hcanon := all_states_canonical t hS.2.2 hg hk h0 hstep
    have hle : steps ≤ members.length := by
      by_contra! hm
      have he := hcanon members.length hm.le le_rfl
      have hn := hstep members.length hm
      rw [he] at hn
      exact t.stage_end_no_step hk.2 ⟨_, hn⟩
    have hlastCanon := hcanon steps le_rfl hle
    have he : steps = members.length := by
      by_contra! hne
      have hlt := lt_of_le_of_ne hle hne
      have hnext := t.stage_step hS.2.2 hg hk hlt
      rw [← hlastCanon, hlast] at hnext
      exact hterminal ⟨_, hnext⟩
    subst steps
    refine ⟨?_, rfl, hlast.symm.trans (hlastCanon.trans t.stage_end)⟩
    intro j
    have hl : j.val < members.length := t.length_eq.symm ▸ j.isLt
    have hj := hcanon j.val hl.le hl.le
    have hj1 := hcanon (j.val + 1) hl hl
    have hnj := hj ▸ hnum j.val hl.le
    have hnj1 := hj1 ▸ hnum (j.val + 1) hl
    exact (stage_closure_iff t j hnj).mp hnj1
  · rintro ⟨htests, rfl, rfl⟩
    refine ⟨Stage S members later, stage_zero, fun j hj => t.stage_step hS.2.2 hg hk hj,
      ?_, t.stage_end, ?_⟩
    · intro j
      induction j with
      | zero =>
        intro _
        simpa [stage_zero] using hS
      | succ j ih =>
        intro hj
        have hl : j < later.length := t.length_eq ▸ (show j < members.length from hj)
        exact (stage_closure_iff t ⟨j, hl⟩ (ih (Nat.le_of_succ_le hj))).mpr (htests ⟨j, hl⟩)
    · rw [← t.stage_end]
      exact t.stage_end_no_step hk.2

end SerradillaOrbit
