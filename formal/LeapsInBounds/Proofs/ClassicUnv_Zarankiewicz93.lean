module

public import LeapsInBounds.Statements.Zarankiewicz
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# `z(9; 3) ≤ 49`

Every `9 × 9` binary matrix avoiding a `3 × 3` all-ones submatrix (`K_{3,3}`)
has at most `49` ones (Guy 1967).

## Proof outline
1. Reduce `ones M ≥ 50` to `ones M = 50` by deleting ones.
2. For any `r₀`, the `8 × d` submatrix on `(univ.erase r₀) × (row M r₀)` avoids
   `K_{2,3}`, giving `∑_{c ∈ row r₀} cdeg c ≤ f(rdeg r₀)` where
   `f d = d + zUb d` with `zUb = [0, 8, 16, 17, 20, 24, 27, 31, 34, 36]`.
   - `d ∈ {0,1,2}`: trivial;
   - `d ∈ {3,4,5}`: row-triple KST counting;
   - `d ∈ {7,8,9}`: column-pair KST counting;
   - `d = 6`: `z(8, 6; 2, 3) ≤ 27` via triple-partition degree analysis.
3. Let `defect(d) = d² - 7d + 39 - f(d) ≥ 0`. Summing over rows and columns
   yields `∑_r defect(r_i) + ∑_c defect(c_j) + slack_r + slack_c = 2`,
   forcing every degree into `{5, 6, 7}` and leaving only two degree profiles:
   - Case 1: `r = c = (7, 6, 6, 6, 5, 5, 5, 5, 5)` with zero slack;
   - Case 2: `r = c = (6, 6, 6, 6, 6, 5, 5, 5, 5)` with slack `(1, 1)`.
4. Both profiles yield immediate elementary contradictions.
-/

namespace LeapsInBounds.Proofs.ClassicUnv_Zarankiewicz93

open Finset LeapsInBounds.Zarankiewicz
open scoped BigOperators

private abbrev I := Fin 9
private abbrev Mat := I → I → Bool

private def row (M : Mat) (r : I) : Finset I := univ.filter fun c => M r c = true
private def col (M : Mat) (c : I) : Finset I := univ.filter fun r => M r c = true
private def rdeg (M : Mat) (r : I) : ℕ := (row M r).card
private def cdeg (M : Mat) (c : I) : ℕ := (col M c).card
private def transp (M : Mat) : Mat := fun r c => M c r

private lemma sum_rdeg (M : Mat) : ∑ r, rdeg M r = ones M := by
  simp only [rdeg, row, ones, card_filter, Fintype.sum_prod_type]

private lemma sum_cdeg (M : Mat) : ∑ c, cdeg M c = ones M := by
  simp only [cdeg, col, ones, card_filter, Fintype.sum_prod_type]
  exact sum_comm

private lemma noK33_transp {M : Mat} (h : ¬ HasAllOnes 3 M) : ¬ HasAllOnes 3 (transp M) := by
  rintro ⟨rs, cs, hrs, hcs, hall⟩
  exact h ⟨cs, rs, hcs, hrs, fun r hr c hc => hall c hc r hr⟩

private lemma rdeg_le (M : Mat) (r : I) : rdeg M r ≤ 9 :=
  (card_le_univ _).trans_eq (Fintype.card_fin 9)

private lemma cdeg_le (M : Mat) (c : I) : cdeg M c ≤ 9 :=
  (card_le_univ _).trans_eq (Fintype.card_fin 9)

/-- Deleting one `true` entry preserves `¬ HasAllOnes 3` and lowers `ones` by `1`. -/
private lemma exists_ones_eq {M : Mat} (h : ¬ HasAllOnes 3 M) {k : ℕ} (hk : k ≤ ones M) :
    ∃ M' : Mat, ¬ HasAllOnes 3 M' ∧ ones M' = k := by
  obtain ⟨d, hd⟩ : ∃ d, ones M = k + d := ⟨ones M - k, by omega⟩
  induction d generalizing M with
  | zero => exact ⟨M, h, by omega⟩
  | succ d ih =>
    have hpos : 0 < (univ.filter fun p : I × I => M p.1 p.2 = true).card := by
      change 0 < ones M; omega
    obtain ⟨⟨r₀, c₀⟩, hp⟩ := card_pos.mp hpos
    let M₁ : Mat := fun r c => if r = r₀ ∧ c = c₀ then false else M r c
    have hno : ¬ HasAllOnes 3 M₁ := by
      rintro ⟨rs, cs, hrs, hcs, hall⟩
      refine h ⟨rs, cs, hrs, hcs, fun r hr c hc => ?_⟩
      have h1 := hall r hr c hc
      simp only [M₁] at h1
      by_cases hcnd : r = r₀ ∧ c = c₀
      · simp [hcnd] at h1
      · simp [hcnd] at h1; exact h1
    have hfilt : (univ.filter fun p : I × I => M₁ p.1 p.2 = true) =
        (univ.filter fun p : I × I => M p.1 p.2 = true).erase (r₀, c₀) := by
      ext ⟨r, c⟩
      simp only [mem_filter, mem_univ, true_and, mem_erase, M₁]
      by_cases h1 : r = r₀ ∧ c = c₀
      · simp [h1]
      · simp [h1]
    have hones : ones M₁ = k + d := by
      unfold ones
      rw [hfilt, card_erase_of_mem hp]
      change ones M - 1 = k + d
      omega
    exact ih hno (by omega) hones

/-! ## Section 1: Bounds on `z(8, d; 2, 3)` -/

private def NoK23 (M : Mat) (R S : Finset I) : Prop :=
  ∀ rs ⊆ R, ∀ cs ⊆ S, rs.card = 2 → cs.card = 3 → ¬ (∀ r ∈ rs, ∀ c ∈ cs, M r c = true)

private lemma noK23_of_row {M : Mat} (h : ¬ HasAllOnes 3 M) (r₀ : I) :
    NoK23 M (univ.erase r₀) (row M r₀) := by
  intro rs hrs cs hcs hrc hcc hall
  have hr₀ : r₀ ∉ rs := fun hm => (mem_erase.mp (hrs hm)).1 rfl
  refine h ⟨insert r₀ rs, cs, by rw [card_insert_of_notMem hr₀, hrc], hcc, fun r hr c hc => ?_⟩
  rcases mem_insert.mp hr with rfl | hr'
  · exact (mem_filter.mp (hcs hc)).2
  · exact hall r hr' c hc

private def zUb : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 16
  | 3 => 17
  | 4 => 20
  | 5 => 24
  | 6 => 27
  | 7 => 31
  | 8 => 34
  | _ => 36

private lemma sub_edges_comm (M : Mat) (R S : Finset I) :
    ∑ r ∈ R, (S.filter fun c => M r c = true).card =
    ∑ c ∈ S, (R.filter fun r => M r c = true).card := by
  simp only [card_filter]
  exact sum_comm

private lemma kst_row_triples {M : Mat} {R S : Finset I} (h : NoK23 M R S) :
    ∑ r ∈ R, (S.filter fun c => M r c = true).card.choose 3 ≤ S.card.choose 3 := by
  have h1 : ∀ r ∈ R, (S.filter fun c => M r c = true).card.choose 3 =
      ((S.powersetCard 3).filter fun t => ∀ c ∈ t, M r c = true).card := by
    intro r _
    rw [← card_powersetCard]
    congr 1
    ext t
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨ht, hc⟩
      exact ⟨⟨fun c hct => (mem_filter.mp (ht hct)).1, hc⟩,
        fun c hct => (mem_filter.mp (ht hct)).2⟩
    · rintro ⟨⟨ht, hc⟩, hall⟩
      exact ⟨fun c hct => mem_filter.mpr ⟨ht hct, hall c hct⟩, hc⟩
  rw [sum_congr rfl h1]
  simp only [card_filter]
  rw [sum_comm]
  calc ∑ t ∈ S.powersetCard 3, ∑ r ∈ R, (if ∀ c ∈ t, M r c = true then 1 else 0)
      ≤ ∑ _t ∈ S.powersetCard 3, 1 := by
        apply sum_le_sum
        intro t ht
        rw [← card_filter]
        by_contra! hgt
        have h2 : 2 ≤ (R.filter fun r => ∀ c ∈ t, M r c = true).card := by omega
        obtain ⟨rs, hrs, hrc⟩ := exists_subset_card_eq h2
        exact h rs (fun r hr => (mem_filter.mp (hrs hr)).1) t (mem_powersetCard.mp ht).1
          hrc (mem_powersetCard.mp ht).2 (fun r hr c hc => (mem_filter.mp (hrs hr)).2 c hc)
    _ = S.card.choose 3 := by simp [card_powersetCard]

private lemma kst_col_pairs {M : Mat} {R S : Finset I} (h : NoK23 M R S) :
    ∑ c ∈ S, (R.filter fun r => M r c = true).card.choose 2 ≤ 2 * R.card.choose 2 := by
  have h1 : ∀ c ∈ S, (R.filter fun r => M r c = true).card.choose 2 =
      ((R.powersetCard 2).filter fun p => ∀ r ∈ p, M r c = true).card := by
    intro c _
    rw [← card_powersetCard]
    congr 1
    ext p
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨hp, hc⟩
      exact ⟨⟨fun r hrp => (mem_filter.mp (hp hrp)).1, hc⟩,
        fun r hrp => (mem_filter.mp (hp hrp)).2⟩
    · rintro ⟨⟨hp, hc⟩, hall⟩
      exact ⟨fun r hrp => mem_filter.mpr ⟨hp hrp, hall r hrp⟩, hc⟩
  rw [sum_congr rfl h1]
  simp only [card_filter]
  rw [sum_comm]
  calc ∑ p ∈ R.powersetCard 2, ∑ c ∈ S, (if ∀ r ∈ p, M r c = true then 1 else 0)
      ≤ ∑ _p ∈ R.powersetCard 2, 2 := by
        apply sum_le_sum
        intro p hp
        rw [← card_filter]
        by_contra! hgt
        have h3 : 3 ≤ (S.filter fun c => ∀ r ∈ p, M r c = true).card := by omega
        obtain ⟨cs, hcs, hcc⟩ := exists_subset_card_eq h3
        exact h p (mem_powersetCard.mp hp).1 cs (fun c hc => (mem_filter.mp (hcs hc)).1)
          (mem_powersetCard.mp hp).2 hcc (fun r hr c hc => (mem_filter.mp (hcs hc)).2 r hr)
    _ = 2 * R.card.choose 2 := by simp [card_powersetCard, Nat.mul_comm]

/-- Key tight case `z(8, 6; 2, 3) ≤ 27`. -/
private lemma z8_6_le_27 {M : Mat} {R S : Finset I} (h : NoK23 M R S)
    (hR : R.card = 8) (hS : S.card = 6) :
    ∑ r ∈ R, (S.filter fun c => M r c = true).card ≤ 27 := by
  by_contra! hgt
  let rowS (r : I) := S.filter fun c => M r c = true
  let a (r : I) := (rowS r).card
  have ha_le (r : I) : a r ≤ 6 := (card_le_card (filter_subset _ S)).trans_eq hS
  have htan : ∀ n : Fin 7, 3 * n.val ≤ n.val.choose 3 + 8 := by decide
  have htan' (r : I) : 3 * a r ≤ (a r).choose 3 + 8 := htan ⟨a r, by have := ha_le r; omega⟩
  have hkst : ∑ r ∈ R, (a r).choose 3 ≤ 20 := by
    have hk := kst_row_triples h
    rw [hS] at hk
    have h20 : Nat.choose 6 3 = 20 := by decide
    rw [h20] at hk
    exact hk
  have hgt' : 27 < ∑ r ∈ R, a r := hgt
  have hsum_tan : 3 * ∑ r ∈ R, a r ≤ (∑ r ∈ R, (a r).choose 3) + 64 := by
    calc 3 * ∑ r ∈ R, a r = ∑ r ∈ R, 3 * a r := by rw [mul_sum]
      _ ≤ ∑ r ∈ R, ((a r).choose 3 + 8) := sum_le_sum fun r _ => htan' r
      _ = (∑ r ∈ R, (a r).choose 3) + 64 := by rw [sum_add_distrib, sum_const, smul_eq_mul, hR]
  have he28 : ∑ r ∈ R, a r = 28 := by omega
  have hc3_20 : ∑ r ∈ R, (a r).choose 3 = 20 := by omega
  have htight_row : ∀ r ∈ R, 3 * a r = (a r).choose 3 + 8 := by
    have hdiff : ∑ r ∈ R, ((a r).choose 3 + 8 - 3 * a r) = 0 := by
      have hadd : (∑ r ∈ R, ((a r).choose 3 + 8 - 3 * a r)) + ∑ r ∈ R, 3 * a r =
          ∑ r ∈ R, ((a r).choose 3 + 8) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun r _ => Nat.sub_add_cancel (htan' r)
      rw [← mul_sum, he28, sum_add_distrib, hc3_20, sum_const, smul_eq_mul, hR] at hadd
      omega
    intro r hr
    have h0 := (sum_eq_zero_iff.mp hdiff) r hr
    have hle := htan' r
    omega
  have ha34 : ∀ r ∈ R, a r = 3 ∨ a r = 4 := by
    intro r hr
    have h1 := htight_row r hr
    have h2 := ha_le r
    have hdec : ∀ n : Fin 7, 3 * n.val = n.val.choose 3 + 8 → n.val = 3 ∨ n.val = 4 := by decide
    exact hdec ⟨a r, by omega⟩ h1
  -- Every triple in S appears in a unique row of R
  have hcov : ∀ t ∈ S.powersetCard 3, (R.filter fun r => t ⊆ rowS r).card = 1 := by
    have hcnt_le : ∀ t ∈ S.powersetCard 3, (R.filter fun r => t ⊆ rowS r).card ≤ 1 := by
      intro t ht
      by_contra! h2
      have hge2 : 2 ≤ (R.filter fun r => t ⊆ rowS r).card := by omega
      obtain ⟨rs, hrs, hrc⟩ := exists_subset_card_eq hge2
      exact h rs (fun r hr => (mem_filter.mp (hrs hr)).1) t (mem_powersetCard.mp ht).1
        hrc (mem_powersetCard.mp ht).2
        (fun r hr c hc => (mem_filter.mp ((mem_filter.mp (hrs hr)).2 hc)).2)
    have hsum_cov : ∑ t ∈ S.powersetCard 3, (R.filter fun r => t ⊆ rowS r).card = 20 := by
      have hswap : ∑ t ∈ S.powersetCard 3, (R.filter fun r => t ⊆ rowS r).card =
          ∑ r ∈ R, ((S.powersetCard 3).filter fun t => t ⊆ rowS r).card := by
        simp only [card_filter]; exact sum_comm
      rw [hswap, ← hc3_20]
      apply sum_congr rfl
      intro r _
      rw [← card_powersetCard]
      congr 1
      ext t
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ => ⟨hsub, hc⟩,
        fun ⟨hsub, hc⟩ => ⟨⟨hsub.trans (filter_subset _ S), hc⟩, hsub⟩⟩
    have hcard_p3 : (S.powersetCard 3).card = 20 := by rw [card_powersetCard, hS]; decide
    have hdiff : ∑ t ∈ S.powersetCard 3, (1 - (R.filter fun r => t ⊆ rowS r).card) = 0 := by
      have hadd : (∑ t ∈ S.powersetCard 3, (1 - (R.filter fun r => t ⊆ rowS r).card)) +
          ∑ t ∈ S.powersetCard 3, (R.filter fun r => t ⊆ rowS r).card =
          ∑ _t ∈ S.powersetCard 3, 1 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun t ht => Nat.sub_add_cancel (hcnt_le t ht)
      rw [hsum_cov, sum_const, smul_eq_mul, hcard_p3] at hadd
      omega
    intro t ht
    have h0 := (sum_eq_zero_iff.mp hdiff) t ht
    have hle := hcnt_le t ht
    omega
  -- Split R into R4 (card 4) and R3 (card 4)
  let R4 := R.filter fun r => a r = 4
  let R3 := R.filter fun r => a r = 3
  have hdisj : Disjoint R4 R3 := by
    rw [Finset.disjoint_filter]; intro r _ h4 h3; omega
  have hunion : R4 ∪ R3 = R := by
    ext r; simp only [mem_union, R4, R3, mem_filter]
    exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
           fun hr => by rcases ha34 r hr with h3 | h4 <;> [exact Or.inr ⟨hr, h3⟩; exact Or.inl ⟨hr, h4⟩]⟩
  have hcards : R4.card + R3.card = 8 := by
    rw [← card_union_of_disjoint hdisj, hunion, hR]
  have hsum_split : 4 * R4.card + 3 * R3.card = 28 := by
    rw [← he28, ← hunion, sum_union hdisj]
    have h4 : ∑ r ∈ R4, a r = 4 * R4.card := by
      rw [sum_congr rfl (fun r hr => (mem_filter.mp hr).2), sum_const, smul_eq_mul, Nat.mul_comm]
    have h3 : ∑ r ∈ R3, a r = 3 * R3.card := by
      rw [sum_congr rfl (fun r hr => (mem_filter.mp hr).2), sum_const, smul_eq_mul, Nat.mul_comm]
    rw [h4, h3]
  have hR4 : R4.card = 4 := by omega
  have hR3 : R3.card = 4 := by omega
  let x (c : I) := (R4.filter fun r => c ∈ rowS r).card
  let y (c : I) := (R3.filter fun r => c ∈ rowS r).card
  have h3xy : ∀ c ∈ S, 3 * x c + y c = 10 := by
    intro c hc
    let Tc := (S.powersetCard 3).filter fun t => c ∈ t
    have hTc_card : Tc.card = 10 := by
      have heq : Tc = ((S.erase c).powersetCard 2).image (insert c) := by
        ext t
        simp only [Tc, mem_filter, mem_powersetCard, mem_image]
        constructor
        · rintro ⟨⟨htS, ht3⟩, hct⟩
          refine ⟨t.erase c, ⟨fun z hz => mem_erase.mpr ⟨(mem_erase.mp hz).1, htS (mem_erase.mp hz).2⟩,
            by rw [card_erase_of_mem hct, ht3]⟩, insert_erase hct⟩
        · rintro ⟨p, ⟨hpS, hp2⟩, rfl⟩
          have hcp : c ∉ p := fun hm => (mem_erase.mp (hpS hm)).1 rfl
          exact ⟨⟨insert_subset hc (fun z hz => (mem_erase.mp (hpS hz)).2),
            by rw [card_insert_of_notMem hcp, hp2]⟩, mem_insert_self c p⟩
      rw [heq, card_image_of_injOn]
      · rw [card_powersetCard, card_erase_of_mem hc, hS]; decide
      · intro p₁ hp₁ p₂ hp₂ heq'
        have h1 : c ∉ p₁ := fun hm => (mem_erase.mp ((mem_powersetCard.mp hp₁).1 hm)).1 rfl
        have h2 : c ∉ p₂ := fun hm => (mem_erase.mp ((mem_powersetCard.mp hp₂).1 hm)).1 rfl
        have := congrArg (fun s => s.erase c) heq'
        simpa [erase_insert h1, erase_insert h2] using this
    have hcount : ∑ t ∈ Tc, (R.filter fun r => t ⊆ rowS r).card = 10 := by
      rw [sum_congr rfl (fun t ht => hcov t (mem_filter.mp ht).1), sum_const, smul_eq_mul, hTc_card]
    have hswap : ∑ t ∈ Tc, (R.filter fun r => t ⊆ rowS r).card =
        ∑ r ∈ R, (Tc.filter fun t => t ⊆ rowS r).card := by
      simp only [card_filter]; exact sum_comm
    have hrow_t : ∀ r ∈ R, (Tc.filter fun t => t ⊆ rowS r).card =
        if c ∈ rowS r then (a r - 1).choose 2 else 0 := by
      intro r _
      by_cases hcr : c ∈ rowS r
      · simp only [hcr, ↓reduceIte]
        have heq : Tc.filter (fun t => t ⊆ rowS r) =
            (((rowS r).erase c).powersetCard 2).image (insert c) := by
          ext t
          simp only [Tc, mem_filter, mem_powersetCard, mem_image]
          constructor
          · rintro ⟨⟨⟨_, ht3⟩, hct⟩, hsub⟩
            refine ⟨t.erase c, ⟨fun z hz => mem_erase.mpr ⟨(mem_erase.mp hz).1, hsub (mem_erase.mp hz).2⟩,
              by rw [card_erase_of_mem hct, ht3]⟩, insert_erase hct⟩
          · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
            have hcp : c ∉ p := fun hm => (mem_erase.mp (hp hm)).1 rfl
            have hsub : insert c p ⊆ rowS r := insert_subset hcr (fun z hz => (mem_erase.mp (hp hz)).2)
            exact ⟨⟨⟨hsub.trans (filter_subset _ S), by rw [card_insert_of_notMem hcp, hp2]⟩,
              mem_insert_self c p⟩, hsub⟩
        rw [heq, card_image_of_injOn]
        · rw [card_powersetCard, card_erase_of_mem hcr]
        · intro p₁ hp₁ p₂ hp₂ heq'
          have h1 : c ∉ p₁ := fun hm => (mem_erase.mp ((mem_powersetCard.mp hp₁).1 hm)).1 rfl
          have h2 : c ∉ p₂ := fun hm => (mem_erase.mp ((mem_powersetCard.mp hp₂).1 hm)).1 rfl
          have := congrArg (fun s => s.erase c) heq'
          simpa [erase_insert h1, erase_insert h2] using this
      · simp only [hcr, ↓reduceIte]
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t ht
        exact hcr ((mem_filter.mp ht).2 (mem_filter.mp (mem_filter.mp ht).1).2)
    rw [hswap, sum_congr rfl hrow_t, ← hunion, sum_union hdisj] at hcount
    have h4 : ∑ r ∈ R4, (if c ∈ rowS r then (a r - 1).choose 2 else 0) = 3 * x c := by
      have : ∀ r ∈ R4, (if c ∈ rowS r then (a r - 1).choose 2 else 0) = if c ∈ rowS r then 3 else 0 := by
        intro r hr; rw [(mem_filter.mp hr).2]; rfl
      rw [sum_congr rfl this, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero, Nat.mul_comm]
    have h3 : ∑ r ∈ R3, (if c ∈ rowS r then (a r - 1).choose 2 else 0) = y c := by
      have : ∀ r ∈ R3, (if c ∈ rowS r then (a r - 1).choose 2 else 0) = if c ∈ rowS r then 1 else 0 := by
        intro r hr; rw [(mem_filter.mp hr).2]; rfl
      rw [sum_congr rfl this, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero, mul_one]
    rw [h4, h3] at hcount
    exact hcount
  have hxy_cases : ∀ c ∈ S, (x c = 2 ∧ y c = 4) ∨ (x c = 3 ∧ y c = 1) := by
    intro c hc
    have h1 := h3xy c hc
    have hxle : x c ≤ 4 := (card_le_card (filter_subset _ R4)).trans_eq hR4
    have hyle : y c ≤ 4 := (card_le_card (filter_subset _ R3)).trans_eq hR3
    omega
  have hsum_x : ∑ c ∈ S, x c = 16 := by
    have : ∑ c ∈ S, x c = ∑ r ∈ R4, a r := by
      simp only [x, card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      have heq : ∀ c ∈ S, (if c ∈ rowS r then 1 else 0) = if M r c = true then 1 else 0 :=
        fun c hc => by simp [rowS, hc]
      rw [sum_congr rfl heq, ← card_filter]
    rw [this, sum_congr rfl (fun r hr => (mem_filter.mp hr).2), sum_const, smul_eq_mul, hR4]
  let S_top := S.filter fun c => y c = 4
  have hStop_card : S_top.card = 2 := by
    have h1 : ∀ c ∈ S, x c + (if y c = 4 then 1 else 0) = 3 := by
      intro c hc; rcases hxy_cases c hc with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]
    have h2 : (∑ c ∈ S, x c) + S_top.card = 18 := by
      calc (∑ c ∈ S, x c) + S_top.card
          = ∑ c ∈ S, (x c + if y c = 4 then 1 else 0) := by
            rw [sum_add_distrib, ← card_filter]
        _ = ∑ _c ∈ S, 3 := sum_congr rfl h1
        _ = 18 := by rw [sum_const, smul_eq_mul, hS]
    omega
  obtain ⟨c₀, c₁, hcne, hStop_eq⟩ := card_eq_two.mp hStop_card
  have hc₀_top : c₀ ∈ S_top := by rw [hStop_eq]; exact mem_insert_self c₀ {c₁}
  have hc₁_top : c₁ ∈ S_top := by rw [hStop_eq]; exact mem_insert_of_mem (mem_singleton_self c₁)
  have hc₀S : c₀ ∈ S := (mem_filter.mp hc₀_top).1
  have hc₁S : c₁ ∈ S := (mem_filter.mp hc₁_top).1
  have hy₀ : y c₀ = 4 := (mem_filter.mp hc₀_top).2
  have hy₁ : y c₁ = 4 := (mem_filter.mp hc₁_top).2
  have hx₀ : x c₀ = 2 := by have := h3xy c₀ hc₀S; omega
  have hR3_has : ∀ r ∈ R3, c₀ ∈ rowS r ∧ c₁ ∈ rowS r := by
    have h0 : R3.filter (fun r => c₀ ∈ rowS r) = R3 :=
      eq_of_subset_of_card_le (filter_subset _ R3) (by rw [hR3]; exact hy₀.ge)
    have h1 : R3.filter (fun r => c₁ ∈ rowS r) = R3 :=
      eq_of_subset_of_card_le (filter_subset _ R3) (by rw [hR3]; exact hy₁.ge)
    intro r hr
    have hr0 : r ∈ R3.filter (fun r => c₀ ∈ rowS r) := by rw [h0]; exact hr
    have hr1 : r ∈ R3.filter (fun r => c₁ ∈ rowS r) := by rw [h1]; exact hr
    exact ⟨(mem_filter.mp hr0).2, (mem_filter.mp hr1).2⟩
  let S_rest := (S.erase c₀).erase c₁
  have hSrest_card : S_rest.card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hcne.symm, hc₁S⟩), card_erase_of_mem hc₀S, hS]
  have hR3_surj : ∀ u ∈ S_rest, ∃ r ∈ R3, u ∈ rowS r := by
    have hcard_u : ∀ r ∈ R3, (((rowS r).erase c₀).erase c₁).card = 1 := by
      intro r hr
      have ⟨h0, h1⟩ := hR3_has r hr
      have ha3 : (rowS r).card = 3 := (mem_filter.mp hr).2
      rw [card_erase_of_mem (mem_erase.mpr ⟨hcne.symm, h1⟩), card_erase_of_mem h0, ha3]
    have hsum_u : ∑ u ∈ S_rest, (R3.filter fun r => u ∈ rowS r).card = 4 := by
      have hsw : ∑ u ∈ S_rest, (R3.filter fun r => u ∈ rowS r).card =
          ∑ r ∈ R3, (S_rest.filter fun u => u ∈ rowS r).card := by
        simp only [card_filter]; exact sum_comm
      rw [hsw]
      have heq : ∀ r ∈ R3, S_rest.filter (fun u => u ∈ rowS r) = ((rowS r).erase c₀).erase c₁ := by
        intro r _
        ext u
        simp only [S_rest, mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨h1, h0, _⟩, hur⟩; exact ⟨h1, h0, hur⟩
        · rintro ⟨h1, h0, hur⟩; exact ⟨⟨h1, h0, (mem_filter.mp hur).1⟩, hur⟩
      rw [sum_congr rfl (fun r hr => by rw [heq r hr, hcard_u r hr]), sum_const, smul_eq_mul, hR3]
    have hle1 : ∀ u ∈ S_rest, (R3.filter fun r => u ∈ rowS r).card ≤ 1 := by
      intro u hu
      by_contra! h2
      have hge2 : 2 ≤ (R3.filter fun r => u ∈ rowS r).card := by omega
      obtain ⟨rs, hrs, hrc⟩ := exists_subset_card_eq hge2
      have hu1 : u ≠ c₁ := (mem_erase.mp hu).1
      have hu0 : u ≠ c₀ := (mem_erase.mp (mem_erase.mp hu).2).1
      have huS : u ∈ S := (mem_erase.mp (mem_erase.mp hu).2).2
      refine h rs (fun r hr => (mem_filter.mp (mem_filter.mp (hrs hr)).1).1) {c₀, c₁, u} ?_ hrc ?_ ?_
      · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp [hcne, hu0.symm]), card_insert_of_notMem (by simp [hu1.symm]), card_singleton]
      · intro r hr z hz
        have hrR3 := (mem_filter.mp (hrs hr)).1
        have hru := (mem_filter.mp (hrs hr)).2
        have ⟨h0, h1⟩ := hR3_has r hrR3
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (mem_filter.mp h0).2
        · exact (mem_filter.mp h1).2
        · exact (mem_filter.mp hru).2
    intro u hu
    by_contra hnone
    have h0 : (R3.filter fun r => u ∈ rowS r).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro r hr; exact hnone ⟨r, (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
    have hle3 : ∑ v ∈ S_rest, (R3.filter fun r => v ∈ rowS r).card ≤ 3 := by
      rw [← sum_erase_add S_rest _ hu, h0, add_zero]
      calc ∑ v ∈ S_rest.erase u, (R3.filter fun r => v ∈ rowS r).card
          ≤ ∑ _v ∈ S_rest.erase u, 1 := sum_le_sum fun v hv => hle1 v (mem_erase.mp hv).2
        _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hu, hSrest_card]
    omega
  have hR4_not_both : ∀ r ∈ R4, ¬ (c₀ ∈ rowS r ∧ c₁ ∈ rowS r) := by
    rintro r hr ⟨h0, h1⟩
    have ha4 : (rowS r).card = 4 := (mem_filter.mp hr).2
    have hcard_r : (((rowS r).erase c₀).erase c₁).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hcne.symm, h1⟩), card_erase_of_mem h0, ha4]
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (((rowS r).erase c₀).erase c₁).card by omega)
    have hu1 : u ≠ c₁ := (mem_erase.mp hu).1
    have hu0 : u ≠ c₀ := (mem_erase.mp (mem_erase.mp hu).2).1
    have hur : u ∈ rowS r := (mem_erase.mp (mem_erase.mp hu).2).2
    have huS : u ∈ S := (mem_filter.mp hur).1
    have hu_rest : u ∈ S_rest := mem_erase.mpr ⟨hu1, mem_erase.mpr ⟨hu0, huS⟩⟩
    obtain ⟨r3, hr3, hur3⟩ := hR3_surj u hu_rest
    have hrne : r ≠ r3 := fun heq => by
      have h4 : a r = 4 := (mem_filter.mp hr).2
      have h3 : a r3 = 3 := (mem_filter.mp hr3).2
      rw [heq] at h4
      omega
    refine h {r, r3} ?_ {c₀, c₁, u} ?_ (card_pair hrne) ?_ ?_
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_filter.mp hr).1
      · exact (mem_filter.mp hr3).1
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [hcne, hu0.symm]), card_insert_of_notMem (by simp [hu1.symm]), card_singleton]
    · intro z hz w hw
      simp only [mem_insert, mem_singleton] at hz hw
      rcases hz with hzEq | hzEq
      · rw [hzEq]
        rcases hw with rfl | rfl | rfl
        · exact (mem_filter.mp h0).2
        · exact (mem_filter.mp h1).2
        · exact (mem_filter.mp hur).2
      · rw [hzEq]
        have ⟨h30, h31⟩ := hR3_has r3 hr3
        rcases hw with rfl | rfl | rfl
        · exact (mem_filter.mp h30).2
        · exact (mem_filter.mp h31).2
        · exact (mem_filter.mp hur3).2
  obtain ⟨r₁, r₂, hrne, hpair⟩ := card_eq_two.mp hx₀
  have hr₁m : r₁ ∈ R4.filter fun r => c₀ ∈ rowS r := by rw [hpair]; exact mem_insert_self r₁ {r₂}
  have hr₂m : r₂ ∈ R4.filter fun r => c₀ ∈ rowS r := by rw [hpair]; exact mem_insert_of_mem (mem_singleton_self r₂)
  have hr₁R4 : r₁ ∈ R4 := (mem_filter.mp hr₁m).1
  have hr₂R4 : r₂ ∈ R4 := (mem_filter.mp hr₂m).1
  have h1c0 : c₀ ∈ rowS r₁ := (mem_filter.mp hr₁m).2
  have h2c0 : c₀ ∈ rowS r₂ := (mem_filter.mp hr₂m).2
  have h1nc1 : c₁ ∉ rowS r₁ := fun h1 => hR4_not_both r₁ hr₁R4 ⟨h1c0, h1⟩
  have h2nc1 : c₁ ∉ rowS r₂ := fun h2 => hR4_not_both r₂ hr₂R4 ⟨h2c0, h2⟩
  let A₁ := (rowS r₁).erase c₀
  let A₂ := (rowS r₂).erase c₀
  have hA₁sub : A₁ ⊆ S_rest := fun z hz =>
    mem_erase.mpr ⟨fun hzc1 => h1nc1 (hzc1 ▸ (mem_erase.mp hz).2),
      mem_erase.mpr ⟨(mem_erase.mp hz).1, (mem_filter.mp (mem_erase.mp hz).2).1⟩⟩
  have hA₂sub : A₂ ⊆ S_rest := fun z hz =>
    mem_erase.mpr ⟨fun hzc1 => h2nc1 (hzc1 ▸ (mem_erase.mp hz).2),
      mem_erase.mpr ⟨(mem_erase.mp hz).1, (mem_filter.mp (mem_erase.mp hz).2).1⟩⟩
  have ha₁4 : (rowS r₁).card = 4 := (mem_filter.mp hr₁R4).2
  have ha₂4 : (rowS r₂).card = 4 := (mem_filter.mp hr₂R4).2
  have hA₁card : A₁.card = 3 := by rw [card_erase_of_mem h1c0, ha₁4]
  have hA₂card : A₂.card = 3 := by rw [card_erase_of_mem h2c0, ha₂4]
  have hunter : 2 ≤ (A₁ ∩ A₂).card := by
    have hu := card_union_add_card_inter A₁ A₂
    have hsub : (A₁ ∪ A₂).card ≤ 4 := (card_le_card (union_subset hA₁sub hA₂sub)).trans_eq hSrest_card
    omega
  obtain ⟨p, hp, hpc⟩ := exists_subset_card_eq hunter
  have hc0p : c₀ ∉ p := fun hm => (mem_erase.mp (mem_inter.mp (hp hm)).1).1 rfl
  refine h {r₁, r₂} ?_ (insert c₀ p) ?_ (card_pair hrne) (by rw [card_insert_of_notMem hc0p, hpc]) ?_
  · intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_filter.mp hr₁R4).1
    · exact (mem_filter.mp hr₂R4).1
  · exact insert_subset hc₀S (fun z hz => (mem_filter.mp (mem_erase.mp (mem_inter.mp (hp hz)).1).2).1)
  · intro z hz w hw
    simp only [mem_insert, mem_singleton] at hz
    rcases mem_insert.mp hw with rfl | hwp
    · rcases hz with rfl | rfl
      · exact (mem_filter.mp h1c0).2
      · exact (mem_filter.mp h2c0).2
    · rcases hz with rfl | rfl
      · exact (mem_filter.mp (mem_erase.mp (mem_inter.mp (hp hwp)).1).2).2
      · exact (mem_filter.mp (mem_erase.mp (mem_inter.mp (hp hwp)).2).2).2

private lemma z8_d_le {M : Mat} {R S : Finset I} (h : NoK23 M R S) (hR : R.card = 8) :
    ∑ r ∈ R, (S.filter fun c => M r c = true).card ≤ zUb S.card := by
  have hSle : S.card ≤ 9 := (card_le_univ S).trans_eq (Fintype.card_fin 9)
  have htriv : ∑ r ∈ R, (S.filter fun c => M r c = true).card ≤ 8 * S.card := by
    calc ∑ r ∈ R, (S.filter fun c => M r c = true).card
        ≤ ∑ _r ∈ R, S.card := sum_le_sum fun r _ => card_le_card (filter_subset _ S)
      _ = 8 * S.card := by rw [sum_const, hR, smul_eq_mul]
  have hrow1 : ∑ r ∈ R, (S.filter fun c => M r c = true).card ≤ S.card.choose 3 + 16 := by
    have htan : ∀ n : Fin 10, n.val ≤ n.val.choose 3 + 2 := by decide
    have hkst := kst_row_triples h
    have hs : ∑ r ∈ R, (S.filter fun c => M r c = true).card ≤
        (∑ r ∈ R, (S.filter fun c => M r c = true).card.choose 3) + 16 := by
      calc ∑ r ∈ R, (S.filter fun c => M r c = true).card
          ≤ ∑ r ∈ R, ((S.filter fun c => M r c = true).card.choose 3 + 2) := by
            apply sum_le_sum; intro r _
            have hlt : (S.filter fun c => M r c = true).card < 10 := by
              have := card_le_card (filter_subset (fun c => M r c = true) S); omega
            exact htan ⟨_, hlt⟩
        _ = (∑ r ∈ R, (S.filter fun c => M r c = true).card.choose 3) + 16 := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, hR]
    omega
  have hrow3 : 3 * ∑ r ∈ R, (S.filter fun c => M r c = true).card ≤ S.card.choose 3 + 64 := by
    have htan : ∀ n : Fin 10, 3 * n.val ≤ n.val.choose 3 + 8 := by decide
    have hkst := kst_row_triples h
    have hs : 3 * ∑ r ∈ R, (S.filter fun c => M r c = true).card ≤
        (∑ r ∈ R, (S.filter fun c => M r c = true).card.choose 3) + 64 := by
      calc 3 * ∑ r ∈ R, (S.filter fun c => M r c = true).card
          = ∑ r ∈ R, 3 * (S.filter fun c => M r c = true).card := by rw [mul_sum]
        _ ≤ ∑ r ∈ R, ((S.filter fun c => M r c = true).card.choose 3 + 8) := by
            apply sum_le_sum; intro r _
            have hlt : (S.filter fun c => M r c = true).card < 10 := by
              have := card_le_card (filter_subset (fun c => M r c = true) S); omega
            exact htan ⟨_, hlt⟩
        _ = (∑ r ∈ R, (S.filter fun c => M r c = true).card.choose 3) + 64 := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, hR]
    omega
  have hcol4 : 4 * ∑ r ∈ R, (S.filter fun c => M r c = true).card ≤ 56 + 10 * S.card := by
    have htan : ∀ n : Fin 9, 4 * n.val ≤ n.val.choose 2 + 10 := by decide
    have hkst := kst_col_pairs h
    rw [hR] at hkst
    have h56 : 2 * Nat.choose 8 2 = 56 := by decide
    rw [h56] at hkst
    rw [sub_edges_comm]
    calc 4 * ∑ c ∈ S, (R.filter fun r => M r c = true).card
        = ∑ c ∈ S, 4 * (R.filter fun r => M r c = true).card := by rw [mul_sum]
      _ ≤ ∑ c ∈ S, ((R.filter fun r => M r c = true).card.choose 2 + 10) := by
          apply sum_le_sum; intro c _
          have hlt : (R.filter fun r => M r c = true).card < 9 := by
            have := card_le_card (filter_subset (fun r => M r c = true) R); omega
          exact htan ⟨_, hlt⟩
      _ = (∑ c ∈ S, (R.filter fun r => M r c = true).card.choose 2) + 10 * S.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ 56 + 10 * S.card := by omega
  rcases Nat.lt_or_eq_of_le hSle with hlt | h9
  · interval_cases hd : S.card
    · simp only [zUb]; omega
    · simp only [zUb]; omega
    · simp only [zUb]; omega
    · simp only [zUb]; norm_num at hrow1; omega
    · simp only [zUb]; norm_num at hrow1; omega
    · simp only [zUb]
      have h53 : Nat.choose 5 3 = 10 := by decide
      rw [h53] at hrow3
      omega
    · simp only [zUb]; exact z8_6_le_27 h hR hd
    · simp only [zUb]; omega
    · simp only [zUb]; omega
  · rw [h9]; simp only [zUb]; rw [h9] at hcol4; omega

private def fBound (d : ℕ) : ℕ := d + zUb d

private lemma row_nbhd_bound {M : Mat} (h : ¬ HasAllOnes 3 M) (r₀ : I) :
    ∑ c ∈ row M r₀, cdeg M c ≤ fBound (rdeg M r₀) := by
  have hsplit : ∑ c ∈ row M r₀, cdeg M c =
      rdeg M r₀ + ∑ r ∈ univ.erase r₀, ((row M r₀).filter fun c => M r c = true).card := by
    rw [sub_edges_comm]
    have hpt : ∀ c ∈ row M r₀, cdeg M c = 1 + ((univ.erase r₀).filter fun r => M r c = true).card := by
      intro c hc
      have hrc : M r₀ c = true := (mem_filter.mp hc).2
      have hmem : r₀ ∈ col M c := mem_filter.mpr ⟨mem_univ r₀, hrc⟩
      have heq : (univ.erase r₀).filter (fun r => M r c = true) = (col M c).erase r₀ := by
        ext r; simp only [mem_filter, mem_erase, col, mem_univ, true_and, and_true]
      rw [heq, cdeg, card_erase_of_mem hmem]
      have hpos : 0 < (col M c).card := card_pos.mpr ⟨r₀, hmem⟩
      omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one]; rfl
  rw [hsplit]
  have hz := z8_d_le (noK23_of_row h r₀) (by rw [card_erase_of_mem (mem_univ r₀)]; decide)
  unfold fBound rdeg
  omega

private lemma col_nbhd_bound {M : Mat} (h : ¬ HasAllOnes 3 M) (c₀ : I) :
    ∑ r ∈ col M c₀, rdeg M r ≤ fBound (cdeg M c₀) :=
  row_nbhd_bound (noK33_transp h) c₀

/-! ## Section 2: Master Quadratic Defect Identity -/

private def defect (d : ℕ) : ℤ := (d : ℤ) ^ 2 - 7 * (d : ℤ) + 39 - (fBound d : ℤ)

private lemma defect_props : ∀ d : Fin 10,
    0 ≤ defect d.val ∧
    (d.val ≠ 5 → d.val ≠ 6 → d.val ≠ 7 → 3 ≤ defect d.val) ∧
    (d.val = 5 → defect d.val = 0) ∧
    (d.val = 6 → defect d.val = 0) ∧
    (d.val = 7 → defect d.val = 1) := by
  decide

private lemma sum_row_cdeg (M : Mat) :
    ∑ r : I, ∑ c ∈ row M r, cdeg M c = ∑ c : I, (cdeg M c) ^ 2 := by
  calc ∑ r : I, ∑ c ∈ row M r, cdeg M c
      = ∑ r : I, ∑ c : I, (if M r c = true then cdeg M c else 0) := by
        apply sum_congr rfl; intro r _; rw [row, sum_filter]
    _ = ∑ c : I, ∑ r : I, (if M r c = true then cdeg M c else 0) := sum_comm
    _ = ∑ c : I, (cdeg M c) ^ 2 := by
        apply sum_congr rfl
        intro c _
        rw [← sum_filter, sum_const, smul_eq_mul, pow_two]
        rfl

private lemma sum_col_rdeg (M : Mat) :
    ∑ c : I, ∑ r ∈ col M c, rdeg M r = ∑ r : I, (rdeg M r) ^ 2 :=
  sum_row_cdeg (transp M)

/-! ## Section 3: Kill Case 1 `(7, 6, 6, 6, 5, 5, 5, 5, 5)` with zero slack -/

private lemma kill_case1 {M : Mat}
    (hr_in : ∀ r : I, rdeg M r = 5 ∨ rdeg M r = 6 ∨ rdeg M r = 7)
    (hc_in : ∀ c : I, cdeg M c = 5 ∨ cdeg M c = 6 ∨ cdeg M c = 7)
    (hr7_card : (univ.filter fun r : I => rdeg M r = 7).card = 1)
    (hc7_card : (univ.filter fun c : I => cdeg M c = 7).card = 1)
    (hr6_card : (univ.filter fun r : I => rdeg M r = 6).card = 3)
    (hc6_card : (univ.filter fun c : I => cdeg M c = 6).card = 3)
    (hr5_card : (univ.filter fun r : I => rdeg M r = 5).card = 5)
    (hr_tight : ∀ r : I, ∑ c ∈ row M r, cdeg M c = fBound (rdeg M r))
    (hc_tight : ∀ c : I, ∑ r ∈ col M c, rdeg M r = fBound (cdeg M c)) : False := by
  let R7 := univ.filter fun r : I => rdeg M r = 7
  let C7 := univ.filter fun c : I => cdeg M c = 7
  let R6 := univ.filter fun r : I => rdeg M r = 6
  let C6 := univ.filter fun c : I => cdeg M c = 6
  let R5 := univ.filter fun r : I => rdeg M r = 5
  obtain ⟨r₀, hr₀_eq⟩ := card_eq_one.mp hr7_card
  obtain ⟨c₀, hc₀_eq⟩ := card_eq_one.mp hc7_card
  have hc₀_mem : c₀ ∈ C7 := by change c₀ ∈ univ.filter fun c : I => cdeg M c = 7; rw [hc₀_eq]; exact mem_singleton_self c₀
  have hr₀_mem : r₀ ∈ R7 := by change r₀ ∈ univ.filter fun r : I => rdeg M r = 7; rw [hr₀_eq]; exact mem_singleton_self r₀
  have hc₀_deg : cdeg M c₀ = 7 := (mem_filter.mp hc₀_mem).2
  have hr₀_deg : rdeg M r₀ = 7 := (mem_filter.mp hr₀_mem).2
  have hrow_form (r : I) :
      ∑ c ∈ row M r, cdeg M c =
        5 * rdeg M r + (if M r c₀ = true then 2 else 0) + (C6.filter fun c => M r c = true).card := by
    have hpt (c : I) : cdeg M c = 5 + (if c = c₀ then 2 else 0) + (if c ∈ C6 then 1 else 0) := by
      have hmem7 : c = c₀ ↔ cdeg M c = 7 := by
        constructor
        · rintro rfl; exact hc₀_deg
        · intro h7
          have hm : c ∈ ({c₀} : Finset I) := by rw [← hc₀_eq]; exact mem_filter.mpr ⟨mem_univ c, h7⟩
          exact mem_singleton.mp hm
      rcases hc_in c with h5 | h6 | h7
      · have hne : c ≠ c₀ := fun h => by have := hmem7.mp h; omega
        simp [h5, hne, C6]
      · have hne : c ≠ c₀ := fun h => by have := hmem7.mp h; omega
        simp [h6, hne, C6]
      · have heq : c = c₀ := hmem7.mpr h7
        subst heq
        simp [C6, hc₀_deg]
    rw [sum_congr rfl (fun c _ => hpt c), sum_add_distrib, sum_add_distrib]
    have h1 : ∑ _c ∈ row M r, 5 = 5 * rdeg M r := by
      rw [sum_const, smul_eq_mul, Nat.mul_comm]; rfl
    have h2 : ∑ c ∈ row M r, (if c = c₀ then 2 else 0) = if M r c₀ = true then 2 else 0 := by
      rw [sum_ite_eq']
      by_cases h : M r c₀ = true <;> simp [row, h]
    have h3 : ∑ c ∈ row M r, (if c ∈ C6 then 1 else 0) = (C6.filter fun c => M r c = true).card := by
      rw [← card_filter]
      congr 1; ext c; simp [row, C6, and_comm]
    rw [h1, h2, h3]
  have hcol_form (c : I) :
      ∑ r ∈ col M c, rdeg M r =
        5 * cdeg M c + (if M r₀ c = true then 2 else 0) + (R6.filter fun r => M r c = true).card := by
    have hpt (r : I) : rdeg M r = 5 + (if r = r₀ then 2 else 0) + (if r ∈ R6 then 1 else 0) := by
      have hmem7 : r = r₀ ↔ rdeg M r = 7 := by
        constructor
        · rintro rfl; exact hr₀_deg
        · intro h7
          have hm : r ∈ ({r₀} : Finset I) := by rw [← hr₀_eq]; exact mem_filter.mpr ⟨mem_univ r, h7⟩
          exact mem_singleton.mp hm
      rcases hr_in r with h5 | h6 | h7
      · have hne : r ≠ r₀ := fun h => by have := hmem7.mp h; omega
        simp [h5, hne, R6]
      · have hne : r ≠ r₀ := fun h => by have := hmem7.mp h; omega
        simp [h6, hne, R6]
      · have heq : r = r₀ := hmem7.mpr h7
        subst heq
        simp [R6, hr₀_deg]
    rw [sum_congr rfl (fun r _ => hpt r), sum_add_distrib, sum_add_distrib]
    have h1 : ∑ _r ∈ col M c, 5 = 5 * cdeg M c := by
      rw [sum_const, smul_eq_mul, Nat.mul_comm]; rfl
    have h2 : ∑ r ∈ col M c, (if r = r₀ then 2 else 0) = if M r₀ c = true then 2 else 0 := by
      rw [sum_ite_eq']
      by_cases h : M r₀ c = true <;> simp [col, h]
    have h3 : ∑ r ∈ col M c, (if r ∈ R6 then 1 else 0) = (R6.filter fun r => M r c = true).card := by
      rw [← card_filter]
      congr 1; ext r; simp [col, R6, and_comm]
    rw [h1, h2, h3]
  have hR5_c0 : ∀ r ∈ R5, M r c₀ = true := by
    intro r hr
    have h5 : rdeg M r = 5 := (mem_filter.mp hr).2
    have ht := hr_tight r
    rw [hrow_form r, h5] at ht
    have hle3 : (C6.filter fun c => M r c = true).card ≤ 3 :=
      (card_le_card (filter_subset _ C6)).trans_eq hc6_card
    have hf5 : fBound 5 = 29 := rfl
    rw [hf5] at ht
    by_contra hne
    simp only [hne, ↓reduceIte] at ht
    omega
  have hc0_split : (if M r₀ c₀ = true then 1 else 0) + (R6.filter fun r => M r c₀ = true).card = 2 := by
    have hdisj1 : Disjoint R7 R6 := by rw [disjoint_filter]; intro r _ h1 h2; omega
    have hdisj2 : Disjoint (R7 ∪ R6) R5 := by
      rw [disjoint_left]; intro r hr1 hr2
      have h5 : rdeg M r = 5 := (mem_filter.mp hr2).2
      rcases mem_union.mp hr1 with h7 | h6
      · have := (mem_filter.mp h7).2; omega
      · have := (mem_filter.mp h6).2; omega
    have huniv : (R7 ∪ R6) ∪ R5 = univ := by
      ext r; simp only [mem_union, mem_univ, iff_true, R7, R6, R5, mem_filter, true_and]
      rcases hr_in r with h5 | h6 | h7
      · exact Or.inr h5
      · exact Or.inl (Or.inr h6)
      · exact Or.inl (Or.inl h7)
    have hsum_c0 : cdeg M c₀ =
        (R7.filter fun r => M r c₀ = true).card +
        (R6.filter fun r => M r c₀ = true).card +
        (R5.filter fun r => M r c₀ = true).card := by
      unfold cdeg col
      rw [← huniv, filter_union,
        card_union_of_disjoint (hdisj2.mono (filter_subset _ _) (filter_subset _ _)),
        filter_union,
        card_union_of_disjoint (hdisj1.mono (filter_subset _ _) (filter_subset _ _))]
    have hR5_all : (R5.filter fun r => M r c₀ = true).card = 5 := by
      rw [filter_true_of_mem hR5_c0, hr5_card]
    have hR7_c0 : (R7.filter fun r => M r c₀ = true).card = if M r₀ c₀ = true then 1 else 0 := by
      rw [show R7 = {r₀} from hr₀_eq]
      by_cases h : M r₀ c₀ = true <;> simp [filter_singleton, h]
    rw [hc₀_deg, hR5_all, hR7_c0] at hsum_c0
    omega
  have hc0_t := hc_tight c₀
  rw [hcol_form c₀, hc₀_deg] at hc0_t
  have hf7 : fBound 7 = 38 := rfl
  rw [hf7] at hc0_t
  have hM00 : M r₀ c₀ = true := by
    by_contra hne; simp only [hne, ↓reduceIte] at hc0_t hc0_split; omega
  have hy1_eq1 : (R6.filter fun r => M r c₀ = true).card = 1 := by
    simp only [hM00, ↓reduceIte] at hc0_split; omega
  let R6_off := R6.filter fun r => M r c₀ = false
  have hR6_off_card : R6_off.card = 2 := by
    have hpart : (R6.filter fun r => M r c₀ = true).card + R6_off.card = 3 := by
      rw [← hr6_card]
      change (R6.filter fun r => M r c₀ = true).card + R6_off.card = R6.card
      rw [← card_union_of_disjoint (by rw [disjoint_filter]; intro r _ h1 h2; rw [h1] at h2; cases h2)]
      congr 1; ext r; simp only [mem_union, mem_filter, R6_off]
      cases M r c₀ <;> simp
    omega
  have hR6_off_all : ∀ r ∈ R6_off, ∀ c ∈ C6, M r c = true := by
    intro r hr c hc
    have hr6 : rdeg M r = 6 := (mem_filter.mp (mem_filter.mp hr).1).2
    have hrc0 : M r c₀ = false := (mem_filter.mp hr).2
    have ht := hr_tight r
    rw [hrow_form r, hr6, hrc0] at ht
    have hf6 : fBound 6 = 33 := rfl
    rw [hf6] at ht
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    have hfull : C6.filter (fun c => M r c = true) = C6 :=
      eq_of_subset_of_card_le (filter_subset _ C6) (by rw [hc6_card]; omega)
    have hcm : c ∈ C6.filter (fun c => M r c = true) := by rw [hfull]; exact hc
    exact (mem_filter.mp hcm).2
  have hr0_t := hr_tight r₀
  rw [hrow_form r₀, hr₀_deg, hM00, hf7] at hr0_t
  simp only [↓reduceIte] at hr0_t
  obtain ⟨cStar, hcStar⟩ := card_pos.mp (show 0 < (C6.filter fun c => M r₀ c = true).card by omega)
  have hcStarC6 : cStar ∈ C6 := (mem_filter.mp hcStar).1
  have hcStar0 : M r₀ cStar = true := (mem_filter.mp hcStar).2
  have hcStar_deg : cdeg M cStar = 6 := (mem_filter.mp hcStarC6).2
  have hsub_off : R6_off ⊆ R6.filter fun r => M r cStar = true :=
    fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, hR6_off_all r hr cStar hcStarC6⟩
  have hge2 : 2 ≤ (R6.filter fun r => M r cStar = true).card := by
    rw [← hR6_off_card]; exact card_le_card hsub_off
  have hct := hc_tight cStar
  rw [hcol_form cStar, hcStar_deg, hcStar0] at hct
  have hf6 : fBound 6 = 33 := rfl
  rw [hf6] at hct
  simp only [↓reduceIte] at hct
  omega

/-! ## Section 4: Kill Case 2 `(6, 6, 6, 6, 6, 5, 5, 5, 5)` with slack `(1, 1)` -/

private lemma kill_case2 {M : Mat} (h : ¬ HasAllOnes 3 M)
    (hr_in : ∀ r : I, rdeg M r = 5 ∨ rdeg M r = 6)
    (hc_in : ∀ c : I, cdeg M c = 5 ∨ cdeg M c = 6)
    (hr6_card : (univ.filter fun r : I => rdeg M r = 6).card = 5)
    (hc6_card : (univ.filter fun c : I => cdeg M c = 6).card = 5)
    (hr5_card : (univ.filter fun r : I => rdeg M r = 5).card = 4) : False := by
  let R6 := univ.filter fun r : I => rdeg M r = 6
  let R5 := univ.filter fun r : I => rdeg M r = 5
  let C6 := univ.filter fun c : I => cdeg M c = 6
  have hdisjR : Disjoint R6 R5 := by rw [disjoint_filter]; intro r _ h6 h5; omega
  have hunivR : R6 ∪ R5 = univ := by
    ext r; simp only [mem_union, mem_univ, iff_true, R6, R5, mem_filter, true_and]
    exact (hr_in r).symm
  let degC6 (r : I) := (C6.filter fun c => M r c = true).card
  have hrow_degC6 (r : I) : ∑ c ∈ row M r, cdeg M c = 5 * rdeg M r + degC6 r := by
    have hpt (c : I) : cdeg M c = 5 + if c ∈ C6 then 1 else 0 := by
      rcases hc_in c with h5 | h6
      · simp [C6, h5]
      · simp [C6, h6]
    rw [sum_congr rfl (fun c _ => hpt c), sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm]
    congr 1
    rw [← card_filter]
    congr 1; ext c; simp [row, C6, and_comm]
  have hR6_le3 : ∀ r ∈ R6, degC6 r ≤ 3 := by
    intro r hr
    have hb := row_nbhd_bound h r
    rw [hrow_degC6 r, (mem_filter.mp hr).2] at hb
    have hf6 : fBound 6 = 33 := rfl
    rw [hf6] at hb; omega
  have hR5_le4 : ∀ r ∈ R5, degC6 r ≤ 4 := by
    intro r hr
    have hb := row_nbhd_bound h r
    rw [hrow_degC6 r, (mem_filter.mp hr).2] at hb
    have hf5 : fBound 5 = 29 := rfl
    rw [hf5] at hb; omega
  have hcol_R6_le3 : ∀ c ∈ C6, (R6.filter fun r => M r c = true).card ≤ 3 := by
    intro c hc
    have hb := col_nbhd_bound h c
    have hpt (r : I) : rdeg M r = 5 + if r ∈ R6 then 1 else 0 := by
      rcases hr_in r with h5 | h6
      · simp [R6, h5]
      · simp [R6, h6]
    have hsum : ∑ r ∈ col M c, rdeg M r = 5 * cdeg M c + (R6.filter fun r => M r c = true).card := by
      rw [sum_congr rfl (fun r _ => hpt r), sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm]
      congr 1
      rw [← card_filter]; congr 1; ext r; simp [col, R6, and_comm]
    rw [hsum, (mem_filter.mp hc).2] at hb
    have hf6 : fBound 6 = 33 := rfl
    rw [hf6] at hb; omega
  have hcol_split (c : I) : (R6.filter fun r => M r c = true).card + (R5.filter fun r => M r c = true).card = cdeg M c := by
    unfold cdeg col
    rw [← hunivR, filter_union, card_union_of_disjoint (hdisjR.mono (filter_subset _ _) (filter_subset _ _))]
  have hcol_R5_ge3 : ∀ c ∈ C6, 3 ≤ (R5.filter fun r => M r c = true).card := by
    intro c hc
    have h1 := hcol_R6_le3 c hc
    have h2 := hcol_split c
    have h6 : cdeg M c = 6 := (mem_filter.mp hc).2
    omega
  let sumA := ∑ r ∈ R6, degC6 r
  let sumC := ∑ r ∈ R5, degC6 r
  have hsumAC : sumA + sumC = 30 := by
    have h1 : sumA + sumC = ∑ r : I, degC6 r := by
      rw [← sum_union hdisjR, hunivR]
    rw [h1]
    calc ∑ r : I, degC6 r = ∑ c ∈ C6, cdeg M c := by
          simp only [degC6, cdeg, col, card_filter]; exact sum_comm
      _ = 30 := by
          rw [sum_congr rfl (fun c hc => (mem_filter.mp hc).2), sum_const, smul_eq_mul, hc6_card]
  have hsumA_le : sumA ≤ 15 := by
    calc sumA ≤ ∑ _r ∈ R6, 3 := sum_le_sum hR6_le3
      _ = 15 := by rw [sum_const, smul_eq_mul, hr6_card]
  have hsumC_le : sumC ≤ 16 := by
    calc sumC ≤ ∑ _r ∈ R5, 4 := sum_le_sum hR5_le4
      _ = 16 := by rw [sum_const, smul_eq_mul, hr5_card]
  -- Helper: any 3 distinct rows of weight 4 in C6 cannot have two missing the same column
  have hmiss_inj : ∀ r₁ r₂ r₃ : I, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
      degC6 r₁ = 4 → degC6 r₂ = 4 → degC6 r₃ = 4 →
      ∀ m : I, m ∈ C6 → M r₁ m = false → M r₂ m = false → False := by
    intro r₁ r₂ r₃ h12 h13 h23 hd1 hd2 hd3 m hm hm1 hm2
    have h1z : (C6.filter fun c => M r₁ c = false).card = 1 := by
      have hp : degC6 r₁ + (C6.filter fun c => M r₁ c = false).card = 5 := by
        rw [← hc6_card]; change degC6 r₁ + _ = C6.card
        rw [← card_union_of_disjoint (by rw [disjoint_filter]; intro c _ h1 h2; rw [h1] at h2; cases h2)]
        congr 1; ext c; simp only [mem_union, mem_filter]; cases M r₁ c <;> simp
      omega
    have h2z : (C6.filter fun c => M r₂ c = false).card = 1 := by
      have hp : degC6 r₂ + (C6.filter fun c => M r₂ c = false).card = 5 := by
        rw [← hc6_card]; change degC6 r₂ + _ = C6.card
        rw [← card_union_of_disjoint (by rw [disjoint_filter]; intro c _ h1 h2; rw [h1] at h2; cases h2)]
        congr 1; ext c; simp only [mem_union, mem_filter]; cases M r₂ c <;> simp
      omega
    have h3z : (C6.filter fun c => M r₃ c = false).card = 1 := by
      have hp : degC6 r₃ + (C6.filter fun c => M r₃ c = false).card = 5 := by
        rw [← hc6_card]; change degC6 r₃ + _ = C6.card
        rw [← card_union_of_disjoint (by rw [disjoint_filter]; intro c _ h1 h2; rw [h1] at h2; cases h2)]
        congr 1; ext c; simp only [mem_union, mem_filter]; cases M r₃ c <;> simp
      omega
    have heq1 : C6.filter (fun c => M r₁ c = false) = {m} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hm, hm1⟩))
        (by rw [h1z, card_singleton])).symm
    have heq2 : C6.filter (fun c => M r₂ c = false) = {m} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hm, hm2⟩))
        (by rw [h2z, card_singleton])).symm
    obtain ⟨m₃, hm₃⟩ := card_eq_one.mp h3z
    have hcard_ge3 : 3 ≤ ((C6.erase m).erase m₃).card := by
      have h1 : (C6.erase m).card = 4 := by rw [card_erase_of_mem hm, hc6_card]
      by_cases hmem : m₃ ∈ C6.erase m
      · have h3 := card_erase_add_one hmem; omega
      · rw [erase_eq_of_notMem hmem]; omega
    obtain ⟨cs, hcs, hcc⟩ := exists_subset_card_eq hcard_ge3
    refine h ⟨{r₁, r₂, r₃}, cs, ?_, hcc, ?_⟩
    · rw [card_insert_of_notMem (by simp [h12, h13]), card_insert_of_notMem (by simp [h23]), card_singleton]
    · intro r hr c hc
      have hcm₃ : c ≠ m₃ := (mem_erase.mp (hcs hc)).1
      have hcm : c ≠ m := (mem_erase.mp (mem_erase.mp (hcs hc)).2).1
      have hcC6 : c ∈ C6 := (mem_erase.mp (mem_erase.mp (hcs hc)).2).2
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with hrEq | hrEq | hrEq
      · rw [hrEq]
        cases hval : M r₁ c
        · exfalso
          have hmem' : c ∈ ({m} : Finset I) := by rw [← heq1]; exact mem_filter.mpr ⟨hcC6, hval⟩
          exact hcm (mem_singleton.mp hmem')
        · rfl
      · rw [hrEq]
        cases hval : M r₂ c
        · exfalso
          have hmem' : c ∈ ({m} : Finset I) := by rw [← heq2]; exact mem_filter.mpr ⟨hcC6, hval⟩
          exact hcm (mem_singleton.mp hmem')
        · rfl
      · rw [hrEq]
        cases hval : M r₃ c
        · exfalso
          have hmem' : c ∈ ({m₃} : Finset I) := by rw [← hm₃]; exact mem_filter.mpr ⟨hcC6, hval⟩
          exact hcm₃ (mem_singleton.mp hmem')
        · rfl
  have hcases : sumC = 16 ∨ sumC = 15 := by omega
  rcases hcases with hC16 | hC15
  · -- Subcase 2a: sumC = 16, sumA = 14
    have hA14 : sumA = 14 := by omega
    have hall4 : ∀ r ∈ R5, degC6 r = 4 := by
      have hdiff : ∑ r ∈ R5, (4 - degC6 r) = 0 := by
        have hadd : (∑ r ∈ R5, (4 - degC6 r)) + sumC = ∑ _r ∈ R5, 4 := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun r hr => Nat.sub_add_cancel (hR5_le4 r hr)
        rw [hC16, sum_const, smul_eq_mul, hr5_card] at hadd; omega
      intro r hr
      have h0 := (sum_eq_zero_iff.mp hdiff) r hr
      have hle := hR5_le4 r hr; omega
    have hsum_R5_cols : ∑ c ∈ C6, (R5.filter fun r => M r c = true).card = 16 := by
      rw [← hC16]; change ∑ c ∈ C6, (R5.filter fun r => M r c = true).card = ∑ r ∈ R5, (C6.filter fun c => M r c = true).card
      simp only [card_filter]; exact sum_comm
    have hmax_col : ∃ u ∈ C6, (R5.filter fun r => M r u = true).card = 4 := by
      by_contra! hlt
      have hle3 : ∀ c ∈ C6, (R5.filter fun r => M r c = true).card ≤ 3 := by
        intro c hc
        have hle4 : (R5.filter fun r => M r c = true).card ≤ 4 :=
          (card_le_card (filter_subset _ R5)).trans_eq hr5_card
        have hne4 := hlt c hc
        omega
      have hle15 : ∑ c ∈ C6, (R5.filter fun r => M r c = true).card ≤ 15 := by
        calc ∑ c ∈ C6, (R5.filter fun r => M r c = true).card
            ≤ ∑ _c ∈ C6, 3 := sum_le_sum hle3
          _ = 15 := by rw [sum_const, smul_eq_mul, hc6_card]
      omega
    obtain ⟨u, huC6, hu4⟩ := hmax_col
    have hu_allR5 : ∀ r ∈ R5, M r u = true := by
      have heq : R5.filter (fun r => M r u = true) = R5 :=
        eq_of_subset_of_card_le (filter_subset _ R5) (by rw [hr5_card]; exact hu4.ge)
      intro r hr
      have hmem : r ∈ R5.filter (fun r => M r u = true) := by rw [heq]; exact hr
      exact (mem_filter.mp hmem).2
    have hmiss_le1 : ∀ c ∈ C6.erase u, (R5.filter fun r => M r c = false).card ≤ 1 := by
      intro c hc
      by_contra! h2
      obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := one_lt_card.mp (show 1 < (R5.filter fun r => M r c = false).card by omega)
      have hrest : ((R5.erase r₁).erase r₂).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, (mem_filter.mp hr₂).1⟩),
            card_erase_of_mem (mem_filter.mp hr₁).1, hr5_card]
      obtain ⟨r₃, hr₃⟩ := card_pos.mp (show 0 < ((R5.erase r₁).erase r₂).card by omega)
      have hr₃R5 : r₃ ∈ R5 := (mem_erase.mp (mem_erase.mp hr₃).2).2
      have h23 : r₂ ≠ r₃ := (mem_erase.mp hr₃).1.symm
      have h13 : r₁ ≠ r₃ := (mem_erase.mp (mem_erase.mp hr₃).2).1.symm
      exact hmiss_inj r₁ r₂ r₃ h12 h13 h23
        (hall4 r₁ (mem_filter.mp hr₁).1) (hall4 r₂ (mem_filter.mp hr₂).1) (hall4 r₃ hr₃R5)
        c (mem_erase.mp hc).2 (mem_filter.mp hr₁).2 (mem_filter.mp hr₂).2
    have hR6_u_le2 : ∀ r ∈ R6, M r u = true → degC6 r ≤ 2 := by
      intro r hr hru
      by_contra! hgt2
      have hge2 : 1 < ((C6.erase u).filter fun c => M r c = true).card := by
        have heq : (C6.filter fun c => M r c = true) = insert u ((C6.erase u).filter fun c => M r c = true) := by
          ext c; simp only [mem_filter, mem_insert, mem_erase]
          by_cases hcu : c = u
          · subst hcu; simp [huC6, hru]
          · simp [hcu]
        have hnot : u ∉ (C6.erase u).filter fun c => M r c = true := by simp
        have hc := congrArg Finset.card heq
        rw [card_insert_of_notMem hnot] at hc
        change degC6 r = _ at hc; omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := one_lt_card.mp hge2
      have hc₁' := mem_filter.mp hc₁
      have hc₂' := mem_filter.mp hc₂
      have hbad1 := hmiss_le1 c₁ hc₁'.1
      have hbad2 := hmiss_le1 c₂ hc₂'.1
      have hgood_ge2 : 2 ≤ (R5.filter fun r' => M r' c₁ = true ∧ M r' c₂ = true).card := by
        have hsub : R5 ⊆ (R5.filter fun r' => M r' c₁ = true ∧ M r' c₂ = true) ∪
            ((R5.filter fun r' => M r' c₁ = false) ∪ (R5.filter fun r' => M r' c₂ = false)) := by
          intro r' hr'
          simp only [mem_union, mem_filter]
          cases h1 : M r' c₁ <;> cases h2 : M r' c₂ <;> simp [hr']
        have h1 := card_le_card hsub
        have h2 := card_union_le (R5.filter fun r' => M r' c₁ = true ∧ M r' c₂ = true)
          ((R5.filter fun r' => M r' c₁ = false) ∪ (R5.filter fun r' => M r' c₂ = false))
        have h3 := card_union_le (R5.filter fun r' => M r' c₁ = false) (R5.filter fun r' => M r' c₂ = false)
        rw [hr5_card] at h1; omega
      obtain ⟨rs, hrs, hrc⟩ := exists_subset_card_eq hgood_ge2
      have hr_not : r ∉ rs := fun hm =>
        disjoint_left.mp hdisjR hr (mem_filter.mp (hrs hm)).1
      refine h ⟨insert r rs, {u, c₁, c₂}, by rw [card_insert_of_notMem hr_not, hrc], ?_, ?_⟩
      · have hcu1 : u ≠ c₁ := (mem_erase.mp hc₁'.1).1.symm
        have hcu2 : u ≠ c₂ := (mem_erase.mp hc₂'.1).1.symm
        rw [card_insert_of_notMem (by simp [hcu1, hcu2]), card_insert_of_notMem (by simp [hcne]), card_singleton]
      · intro r' hr' c' hc'
        simp only [mem_insert, mem_singleton] at hc'
        rcases mem_insert.mp hr' with rfl | hr's
        · rcases hc' with rfl | rfl | rfl
          · exact hru
          · exact hc₁'.2
          · exact hc₂'.2
        · have hf := mem_filter.mp (hrs hr's)
          rcases hc' with rfl | rfl | rfl
          · exact hu_allR5 r' hf.1
          · exact hf.2.1
          · exact hf.2.2
    have hu_R6 : (R6.filter fun r => M r u = true).card = 2 := by
      have h1 := hcol_split u
      have h6 : cdeg M u = 6 := (mem_filter.mp huC6).2
      omega
    have hadd : sumA + (R6.filter fun r => M r u = true).card ≤ 15 := by
      calc sumA + (R6.filter fun r => M r u = true).card
          = ∑ r ∈ R6, (degC6 r + if M r u = true then 1 else 0) := by
            rw [sum_add_distrib, ← card_filter]
        _ ≤ ∑ _r ∈ R6, 3 := sum_le_sum fun r hr => by
            have h1 := hR6_le3 r hr
            cases hru : M r u
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte]; have := hR6_u_le2 r hr hru; omega
        _ = 15 := by rw [sum_const, smul_eq_mul, hr6_card]
    omega
  · -- Subcase 2b: sumC = 15, sumA = 15
    have hA15 : sumA = 15 := by omega
    have hR6_eq3 : ∀ r ∈ R6, degC6 r = 3 := by
      have hdiff : ∑ r ∈ R6, (3 - degC6 r) = 0 := by
        have hadd : (∑ r ∈ R6, (3 - degC6 r)) + sumA = ∑ _r ∈ R6, 3 := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun r hr => Nat.sub_add_cancel (hR6_le3 r hr)
        rw [hA15, sum_const, smul_eq_mul, hr6_card] at hadd; omega
      intro r hr
      have h0 := (sum_eq_zero_iff.mp hdiff) r hr
      have hle := hR6_le3 r hr; omega
    have hdiffC : ∑ r ∈ R5, (4 - degC6 r) = 1 := by
      have hadd : (∑ r ∈ R5, (4 - degC6 r)) + sumC = ∑ _r ∈ R5, 4 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun r hr => Nat.sub_add_cancel (hR5_le4 r hr)
      rw [hC15, sum_const, smul_eq_mul, hr5_card] at hadd; omega
    have hex_r4 : ∃ r₄ ∈ R5, degC6 r₄ = 3 := by
      by_contra! hall
      have h0 : ∑ r ∈ R5, (4 - degC6 r) = 0 := by
        apply sum_eq_zero
        intro r hr
        have hle := hR5_le4 r hr
        have hne := hall r hr
        by_contra hpos
        have hge2 : 2 ≤ 4 - degC6 r := by omega
        have hge2' : 2 ≤ ∑ r' ∈ R5, (4 - degC6 r') :=
          hge2.trans (single_le_sum (f := fun r' => 4 - degC6 r') (fun _ _ => Nat.zero_le _) hr)
        omega
      omega
    obtain ⟨r₄, hr₄R5, hr₄deg⟩ := hex_r4
    let R5_4 := R5.erase r₄
    have hR54_card : R5_4.card = 3 := by rw [card_erase_of_mem hr₄R5, hr5_card]
    have hR54_eq4 : ∀ r ∈ R5_4, degC6 r = 4 := by
      have hrest : ∑ r ∈ R5_4, (4 - degC6 r) = 0 := by
        have h1 := sum_erase_add R5 (fun r => 4 - degC6 r) hr₄R5
        change (∑ r ∈ R5_4, (4 - degC6 r)) + (4 - degC6 r₄) = ∑ r ∈ R5, (4 - degC6 r) at h1
        rw [hdiffC, hr₄deg] at h1; omega
      intro r hr
      have h0 := (sum_eq_zero_iff.mp hrest) r hr
      have hle := hR5_le4 r (mem_erase.mp hr).2; omega
    let M3 := C6.filter fun c => ∃ r ∈ R5_4, M r c = false
    have hmiss_unique : ∀ c ∈ C6, (R5_4.filter fun r => M r c = false).card ≤ 1 := by
      intro c hc
      by_contra! h2
      obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := one_lt_card.mp (show 1 < (R5_4.filter fun r => M r c = false).card by omega)
      have h3c : ((R5_4.erase r₁).erase r₂).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, (mem_filter.mp hr₂).1⟩),
            card_erase_of_mem (mem_filter.mp hr₁).1, hR54_card]
      obtain ⟨r₃, hr₃⟩ := card_pos.mp (show 0 < ((R5_4.erase r₁).erase r₂).card by omega)
      have hr₃m : r₃ ∈ R5_4 := (mem_erase.mp (mem_erase.mp hr₃).2).2
      have h23 : r₂ ≠ r₃ := (mem_erase.mp hr₃).1.symm
      have h13 : r₁ ≠ r₃ := (mem_erase.mp (mem_erase.mp hr₃).2).1.symm
      exact hmiss_inj r₁ r₂ r₃ h12 h13 h23
        (hR54_eq4 r₁ (mem_filter.mp hr₁).1) (hR54_eq4 r₂ (mem_filter.mp hr₂).1) (hR54_eq4 r₃ hr₃m)
        c hc (mem_filter.mp hr₁).2 (mem_filter.mp hr₂).2
    have hsum_zeros_R54 : ∑ c ∈ C6, (R5_4.filter fun r => M r c = false).card = 3 := by
      have hsw : ∑ c ∈ C6, (R5_4.filter fun r => M r c = false).card =
          ∑ r ∈ R5_4, (C6.filter fun c => M r c = false).card := by
        simp only [card_filter]; exact sum_comm
      rw [hsw]
      have h1 : ∀ r ∈ R5_4, (C6.filter fun c => M r c = false).card = 1 := by
        intro r hr
        have hp : degC6 r + (C6.filter fun c => M r c = false).card = 5 := by
          rw [← hc6_card]; change degC6 r + _ = C6.card
          rw [← card_union_of_disjoint (by rw [disjoint_filter]; intro c _ h1 h2; rw [h1] at h2; cases h2)]
          congr 1; ext c; simp only [mem_union, mem_filter]; cases M r c <;> simp
        have h4 := hR54_eq4 r hr
        omega
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, hR54_card]
    have hM3_card : M3.card = 3 := by
      have h1 : ∀ c ∈ C6, (R5_4.filter fun r => M r c = false).card = if c ∈ M3 then 1 else 0 := by
        intro c hc
        by_cases hm : c ∈ M3
        · simp only [hm, ↓reduceIte]
          obtain ⟨r, hr, hrc⟩ := (mem_filter.mp hm).2
          have hge1 : 1 ≤ (R5_4.filter fun r => M r c = false).card :=
            card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, hrc⟩⟩
          have hle1 := hmiss_unique c hc; omega
        · simp only [hm, ↓reduceIte]
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro r hr
          exact hm (mem_filter.mpr ⟨hc, r, (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩)
      rw [sum_congr rfl h1, ← card_filter] at hsum_zeros_R54
      have heq : C6.filter (fun c => c ∈ M3) = M3 := by
        ext c; simp only [mem_filter, M3]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      rw [heq] at hsum_zeros_R54; exact hsum_zeros_R54
    have hr4_has_M3 : ∀ c ∈ M3, M r₄ c = true := by
      intro c hc
      have hcC6 : c ∈ C6 := (mem_filter.mp hc).1
      obtain ⟨r, hr, hrc⟩ := (mem_filter.mp hc).2
      have hne : r ≠ r₄ := (mem_erase.mp hr).1
      by_contra hfalse
      have hrf : M r₄ c = false := by cases hval : M r₄ c <;> simp_all
      have hsub : ({r, r₄} : Finset I) ⊆ R5.filter fun r' => M r' c = false := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨(mem_erase.mp hr).2, hrc⟩
        · exact mem_filter.mpr ⟨hr₄R5, hrf⟩
      have hf_ge2 : 2 ≤ (R5.filter fun r' => M r' c = false).card :=
        (card_pair hne).symm.trans_le (card_le_card hsub)
      have hp : (R5.filter fun r' => M r' c = true).card + (R5.filter fun r' => M r' c = false).card = 4 := by
        rw [← hr5_card]; change _ = R5.card
        rw [← card_union_of_disjoint (by rw [disjoint_filter]; intro r' _ h1 h2; rw [h1] at h2; cases h2)]
        congr 1; ext r'; simp only [mem_union, mem_filter]; cases M r' c <;> simp
      have hge3 := hcol_R5_ge3 c hcC6
      omega
    let UV := C6 \ M3
    have hUV_card : UV.card = 2 := by
      rw [card_sdiff_of_subset (filter_subset _ C6), hc6_card, hM3_card]
    obtain ⟨u, v, huv, hUV_eq⟩ := card_eq_two.mp hUV_card
    have huUV : u ∈ UV := by rw [hUV_eq]; exact mem_insert_self u {v}
    have hvUV : v ∈ UV := by rw [hUV_eq]; exact mem_insert_of_mem (mem_singleton_self v)
    have huC6 : u ∈ C6 := (mem_sdiff.mp huUV).1
    have hvC6 : v ∈ C6 := (mem_sdiff.mp hvUV).1
    have hu_notM3 : u ∉ M3 := (mem_sdiff.mp huUV).2
    have hv_notM3 : v ∉ M3 := (mem_sdiff.mp hvUV).2
    have hr4_eq_M3 : C6.filter (fun c => M r₄ c = true) = M3 :=
      (eq_of_subset_of_card_le (fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, hr4_has_M3 c hc⟩)
        (by rw [hM3_card]; exact hr₄deg.le)).symm
    have hr4_u : M r₄ u = false := by
      cases hval : M r₄ u
      · rfl
      · exfalso
        have hm : u ∈ M3 := by rw [← hr4_eq_M3]; exact mem_filter.mpr ⟨huC6, hval⟩
        exact hu_notM3 hm
    have hr4_v : M r₄ v = false := by
      cases hval : M r₄ v
      · rfl
      · exfalso
        have hm : v ∈ M3 := by rw [← hr4_eq_M3]; exact mem_filter.mpr ⟨hvC6, hval⟩
        exact hv_notM3 hm
    have hu_R54 : ∀ r ∈ R5_4, M r u = true := by
      intro r hr; cases hval : M r u
      · exfalso; exact hu_notM3 (mem_filter.mpr ⟨huC6, r, hr, hval⟩)
      · rfl
    have hv_R54 : ∀ r ∈ R5_4, M r v = true := by
      intro r hr; cases hval : M r v
      · exfalso; exact hv_notM3 (mem_filter.mpr ⟨hvC6, r, hr, hval⟩)
      · rfl
    have hu_R5_eq3 : (R5.filter fun r => M r u = true).card = 3 := by
      have heq : R5.filter (fun r => M r u = true) = R5_4 := by
        ext r; simp only [mem_filter, R5_4, mem_erase]
        constructor
        · rintro ⟨hr, hru⟩
          refine ⟨fun heq => ?_, hr⟩
          rw [heq, hr4_u] at hru; cases hru
        · rintro ⟨hne, hr⟩
          exact ⟨hr, hu_R54 r (mem_erase.mpr ⟨hne, hr⟩)⟩
      rw [heq, hR54_card]
    have hv_R5_eq3 : (R5.filter fun r => M r v = true).card = 3 := by
      have heq : R5.filter (fun r => M r v = true) = R5_4 := by
        ext r; simp only [mem_filter, R5_4, mem_erase]
        constructor
        · rintro ⟨hr, hrv⟩
          refine ⟨fun heq => ?_, hr⟩
          rw [heq, hr4_v] at hrv; cases hrv
        · rintro ⟨hne, hr⟩
          exact ⟨hr, hv_R54 r (mem_erase.mpr ⟨hne, hr⟩)⟩
      rw [heq, hR54_card]
    have hu_R6 : (R6.filter fun r => M r u = true).card = 3 := by
      have h1 := hcol_split u; have h6 : cdeg M u = 6 := (mem_filter.mp huC6).2; omega
    have hv_R6 : (R6.filter fun r => M r v = true).card = 3 := by
      have h1 := hcol_split v; have h6 : cdeg M v = 6 := (mem_filter.mp hvC6).2; omega
    have hinter_pos : 0 < ((R6.filter fun r => M r u = true) ∩ (R6.filter fun r => M r v = true)).card := by
      have h1 := card_union_add_card_inter (R6.filter fun r => M r u = true) (R6.filter fun r => M r v = true)
      have h2 : ((R6.filter fun r => M r u = true) ∪ (R6.filter fun r => M r v = true)).card ≤ 5 :=
        (card_le_card (union_subset (filter_subset _ R6) (filter_subset _ R6))).trans_eq hr6_card
      omega
    obtain ⟨r, hr_int⟩ := card_pos.mp hinter_pos
    have hrR6 : r ∈ R6 := (mem_filter.mp (mem_inter.mp hr_int).1).1
    have hru : M r u = true := (mem_filter.mp (mem_inter.mp hr_int).1).2
    have hrv : M r v = true := (mem_filter.mp (mem_inter.mp hr_int).2).2
    have hrem_pos : 0 < (((C6.filter fun c => M r c = true).erase u).erase v).card := by
      have h1 : u ∈ C6.filter fun c => M r c = true := mem_filter.mpr ⟨huC6, hru⟩
      have h2 : v ∈ (C6.filter fun c => M r c = true).erase u :=
        mem_erase.mpr ⟨huv.symm, mem_filter.mpr ⟨hvC6, hrv⟩⟩
      rw [card_erase_of_mem h2, card_erase_of_mem h1]
      have h3 : (C6.filter fun c => M r c = true).card = 3 := hR6_eq3 r hrR6
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hrem_pos
    have hwv : w ≠ v := (mem_erase.mp hw).1
    have hwu : w ≠ u := (mem_erase.mp (mem_erase.mp hw).2).1
    have hwC6 : w ∈ C6 := (mem_filter.mp (mem_erase.mp (mem_erase.mp hw).2).2).1
    have hrw : M r w = true := (mem_filter.mp (mem_erase.mp (mem_erase.mp hw).2).2).2
    have hw_R54_ge2 : 2 ≤ (R5_4.filter fun r' => M r' w = true).card := by
      have hle1 := hmiss_unique w hwC6
      have hp : (R5_4.filter fun r' => M r' w = true).card + (R5_4.filter fun r' => M r' w = false).card = 3 := by
        rw [← hR54_card, ← card_union_of_disjoint (by rw [disjoint_filter]; intro r' _ h1 h2; rw [h1] at h2; cases h2)]
        congr 1; ext r'; simp only [mem_union, mem_filter]; cases M r' w <;> simp
      omega
    obtain ⟨rs, hrs, hrc⟩ := exists_subset_card_eq hw_R54_ge2
    have hr_not : r ∉ rs := fun hm =>
      disjoint_left.mp hdisjR hrR6 (mem_erase.mp (mem_filter.mp (hrs hm)).1).2
    refine h ⟨insert r rs, {u, v, w}, by rw [card_insert_of_notMem hr_not, hrc], ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [huv, hwu.symm]), card_insert_of_notMem (by simp [hwv.symm]), card_singleton]
    · intro r' hr' c' hc'
      simp only [mem_insert, mem_singleton] at hc'
      rcases mem_insert.mp hr' with rfl | hr's
      · rcases hc' with rfl | rfl | rfl
        · exact hru
        · exact hrv
        · exact hrw
      · have hf := mem_filter.mp (hrs hr's)
        rcases hc' with rfl | rfl | rfl
        · exact hu_R54 r' hf.1
        · exact hv_R54 r' hf.1
        · exact hf.2

/-! ## Section 5: Main Theorem `z(9; 3) ≤ 49` -/

/-- `z(9; 3) ≤ 49`: every `9 × 9` binary matrix without a `3 × 3` all-ones submatrix has at most `49` ones. -/
public theorem upper : UpperBound 9 3 49 := by
  intro M0 hM0
  by_contra! hgt
  obtain ⟨M, h, h50⟩ := exists_ones_eq hM0 (show 50 ≤ ones M0 by omega)
  have hsum_r : (∑ r : I, (rdeg M r : ℤ)) = 50 := by exact_mod_cast (sum_rdeg M).trans h50
  have hsum_c : (∑ c : I, (cdeg M c : ℤ)) = 50 := by exact_mod_cast (sum_cdeg M).trans h50
  let rSlack (r : I) : ℤ := (fBound (rdeg M r) : ℤ) - (∑ c ∈ row M r, (cdeg M c : ℤ))
  let cSlack (c : I) : ℤ := (fBound (cdeg M c) : ℤ) - (∑ r ∈ col M c, (rdeg M r : ℤ))
  have hrSlack_nn (r : I) : 0 ≤ rSlack r := by
    have hb := row_nbhd_bound h r
    have hcast : (∑ c ∈ row M r, (cdeg M c : ℤ)) = ((∑ c ∈ row M r, cdeg M c : ℕ) : ℤ) := by
      push_cast; rfl
    unfold rSlack; rw [hcast]; omega
  have hcSlack_nn (c : I) : 0 ≤ cSlack c := by
    have hb := col_nbhd_bound h c
    have hcast : (∑ r ∈ col M c, (rdeg M r : ℤ)) = ((∑ r ∈ col M c, rdeg M r : ℕ) : ℤ) := by
      push_cast; rfl
    unfold cSlack; rw [hcast]; omega
  have hdef_r_nn (r : I) : 0 ≤ defect (rdeg M r) :=
    (defect_props ⟨rdeg M r, by have := rdeg_le M r; omega⟩).1
  have hdef_c_nn (c : I) : 0 ≤ defect (cdeg M c) :=
    (defect_props ⟨cdeg M c, by have := cdeg_le M c; omega⟩).1
  have hsum_rc : (∑ r : I, ∑ c ∈ row M r, (cdeg M c : ℤ)) = ∑ c : I, (cdeg M c : ℤ) ^ 2 := by
    have := sum_row_cdeg M
    exact_mod_cast this
  have hsum_cr : (∑ c : I, ∑ r ∈ col M c, (rdeg M r : ℤ)) = ∑ r : I, (rdeg M r : ℤ) ^ 2 := by
    have := sum_col_rdeg M
    exact_mod_cast this
  have h1 : (∑ r : I, defect (rdeg M r)) + (∑ r : I, rSlack r) =
      (∑ r : I, (rdeg M r : ℤ) ^ 2) - (∑ c : I, (cdeg M c : ℤ) ^ 2) + 1 := by
    have hcombine : (∑ r : I, defect (rdeg M r)) + (∑ r : I, rSlack r) =
        ∑ r : I, ((rdeg M r : ℤ) ^ 2 - 7 * (rdeg M r : ℤ) + 39 - ∑ c ∈ row M r, (cdeg M c : ℤ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro r _; unfold defect rSlack; ring
    rw [hcombine, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_r, hsum_rc]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 : (∑ c : I, defect (cdeg M c)) + (∑ c : I, cSlack c) =
      (∑ c : I, (cdeg M c : ℤ) ^ 2) - (∑ r : I, (rdeg M r : ℤ) ^ 2) + 1 := by
    have hcombine : (∑ c : I, defect (cdeg M c)) + (∑ c : I, cSlack c) =
        ∑ c : I, ((cdeg M c : ℤ) ^ 2 - 7 * (cdeg M c : ℤ) + 39 - ∑ r ∈ col M c, (rdeg M r : ℤ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro c _; unfold defect cSlack; ring
    rw [hcombine, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_c, hsum_cr]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have htot : (∑ r : I, defect (rdeg M r)) + (∑ r : I, rSlack r) +
      (∑ c : I, defect (cdeg M c)) + (∑ c : I, cSlack c) = 2 := by
    linarith
  have hr_in : ∀ r : I, rdeg M r = 5 ∨ rdeg M r = 6 ∨ rdeg M r = 7 := by
    intro r
    by_contra hnot
    push Not at hnot
    have hge3 : 3 ≤ defect (rdeg M r) :=
      (defect_props ⟨rdeg M r, by have := rdeg_le M r; omega⟩).2.1 hnot.1 hnot.2.1 hnot.2.2
    have hsr : 3 ≤ ∑ r' : I, defect (rdeg M r') :=
      hge3.trans (single_le_sum (fun r' _ => hdef_r_nn r') (mem_univ r))
    have hnn1 : 0 ≤ ∑ r' : I, rSlack r' := sum_nonneg fun r' _ => hrSlack_nn r'
    have hnn2 : 0 ≤ ∑ c' : I, defect (cdeg M c') := sum_nonneg fun c' _ => hdef_c_nn c'
    have hnn3 : 0 ≤ ∑ c' : I, cSlack c' := sum_nonneg fun c' _ => hcSlack_nn c'
    linarith
  have hc_in : ∀ c : I, cdeg M c = 5 ∨ cdeg M c = 6 ∨ cdeg M c = 7 := by
    intro c
    by_contra hnot
    push Not at hnot
    have hge3 : 3 ≤ defect (cdeg M c) :=
      (defect_props ⟨cdeg M c, by have := cdeg_le M c; omega⟩).2.1 hnot.1 hnot.2.1 hnot.2.2
    have hsc : 3 ≤ ∑ c' : I, defect (cdeg M c') :=
      hge3.trans (single_le_sum (fun c' _ => hdef_c_nn c') (mem_univ c))
    have hnn1 : 0 ≤ ∑ r' : I, defect (rdeg M r') := sum_nonneg fun r' _ => hdef_r_nn r'
    have hnn2 : 0 ≤ ∑ r' : I, rSlack r' := sum_nonneg fun r' _ => hrSlack_nn r'
    have hnn3 : 0 ≤ ∑ c' : I, cSlack c' := sum_nonneg fun c' _ => hcSlack_nn c'
    linarith
  let m7 := (univ.filter fun r : I => rdeg M r = 7).card
  let k7 := (univ.filter fun c : I => cdeg M c = 7).card
  have hdef_r_eq : (∑ r : I, defect (rdeg M r)) = (m7 : ℤ) := by
    have hpt (r : I) : defect (rdeg M r) = if rdeg M r = 7 then (1 : ℤ) else 0 := by
      rcases hr_in r with h5 | h6 | h7
      · rw [h5]; decide
      · rw [h6]; decide
      · rw [h7]; decide
    rw [sum_congr rfl (fun r _ => hpt r), sum_boole]
  have hdef_c_eq : (∑ c : I, defect (cdeg M c)) = (k7 : ℤ) := by
    have hpt (c : I) : defect (cdeg M c) = if cdeg M c = 7 then (1 : ℤ) else 0 := by
      rcases hc_in c with h5 | h6 | h7
      · rw [h5]; decide
      · rw [h6]; decide
      · rw [h7]; decide
    rw [sum_congr rfl (fun c _ => hpt c), sum_boole]
  have hsq_r : (∑ r : I, (rdeg M r : ℤ) ^ 2) = 280 + 2 * (m7 : ℤ) := by
    have hpt (r : I) : (rdeg M r : ℤ) ^ 2 = 11 * (rdeg M r : ℤ) - 30 + if rdeg M r = 7 then 2 else 0 := by
      rcases hr_in r with h5 | h6 | h7
      · simp [h5]
      · simp [h6]
      · simp [h7]
    rw [sum_congr rfl (fun r _ => hpt r), sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_r]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite]
    change 11 * 50 - 9 * 30 + ((m7 : ℤ) * 2 + 0) = 280 + 2 * (m7 : ℤ)
    ring
  have hsq_c : (∑ c : I, (cdeg M c : ℤ) ^ 2) = 280 + 2 * (k7 : ℤ) := by
    have hpt (c : I) : (cdeg M c : ℤ) ^ 2 = 11 * (cdeg M c : ℤ) - 30 + if cdeg M c = 7 then 2 else 0 := by
      rcases hc_in c with h5 | h6 | h7
      · simp [h5]
      · simp [h6]
      · simp [h7]
    rw [sum_congr rfl (fun c _ => hpt c), sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_c]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite]
    change 11 * 50 - 9 * 30 + ((k7 : ℤ) * 2 + 0) = 280 + 2 * (k7 : ℤ)
    ring
  rw [hdef_r_eq, hsq_r, hsq_c] at h1
  rw [hdef_c_eq, hsq_r, hsq_c] at h2
  have hsr_nn : 0 ≤ ∑ r : I, rSlack r := sum_nonneg fun r _ => hrSlack_nn r
  have hsc_nn : 0 ≤ ∑ c : I, cSlack c := sum_nonneg fun c _ => hcSlack_nn c
  have hmk : (m7 = 0 ∧ k7 = 0) ∨ (m7 = 1 ∧ k7 = 1 ∧ (∑ r : I, rSlack r) = 0 ∧ (∑ c : I, cSlack c) = 0) := by
    omega
  let m6 := (univ.filter fun r : I => rdeg M r = 6).card
  let m5 := (univ.filter fun r : I => rdeg M r = 5).card
  let k6 := (univ.filter fun c : I => cdeg M c = 6).card
  let k5 := (univ.filter fun c : I => cdeg M c = 5).card
  have hrcnt : m5 + m6 + m7 = 9 ∧ 5 * m5 + 6 * m6 + 7 * m7 = 50 := by
    have h1' : ∑ r : I, ((if rdeg M r = 5 then 1 else 0) + (if rdeg M r = 6 then 1 else 0) + (if rdeg M r = 7 then 1 else 0)) = 9 := by
      have : ∀ r : I, (if rdeg M r = 5 then 1 else 0) + (if rdeg M r = 6 then 1 else 0) + (if rdeg M r = 7 then 1 else 0) = 1 := by
        intro r; rcases hr_in r with h5 | h6 | h7
        · simp [h5]
        · simp [h6]
        · simp [h7]
      rw [sum_congr rfl (fun r _ => this r)]; decide
    have h2' : ∑ r : I, ((if rdeg M r = 5 then 5 else 0) + (if rdeg M r = 6 then 6 else 0) + (if rdeg M r = 7 then 7 else 0)) = 50 := by
      have : ∀ r : I, (if rdeg M r = 5 then 5 else 0) + (if rdeg M r = 6 then 6 else 0) + (if rdeg M r = 7 then 7 else 0) = rdeg M r := by
        intro r; rcases hr_in r with h5 | h6 | h7
        · simp [h5]
        · simp [h6]
        · simp [h7]
      rw [sum_congr rfl (fun r _ => this r), sum_rdeg, h50]
    simp only [sum_add_distrib, sum_ite, sum_const, smul_eq_mul, mul_one, mul_zero, add_zero] at h1' h2'
    change m5 + m6 + m7 = 9 at h1'
    change m5 * 5 + m6 * 6 + m7 * 7 = 50 at h2'
    constructor <;> omega
  have hccnt : k5 + k6 + k7 = 9 ∧ 5 * k5 + 6 * k6 + 7 * k7 = 50 := by
    have h1' : ∑ c : I, ((if cdeg M c = 5 then 1 else 0) + (if cdeg M c = 6 then 1 else 0) + (if cdeg M c = 7 then 1 else 0)) = 9 := by
      have : ∀ c : I, (if cdeg M c = 5 then 1 else 0) + (if cdeg M c = 6 then 1 else 0) + (if cdeg M c = 7 then 1 else 0) = 1 := by
        intro c; rcases hc_in c with h5 | h6 | h7
        · simp [h5]
        · simp [h6]
        · simp [h7]
      rw [sum_congr rfl (fun c _ => this c)]; decide
    have h2' : ∑ c : I, ((if cdeg M c = 5 then 5 else 0) + (if cdeg M c = 6 then 6 else 0) + (if cdeg M c = 7 then 7 else 0)) = 50 := by
      have : ∀ c : I, (if cdeg M c = 5 then 5 else 0) + (if cdeg M c = 6 then 6 else 0) + (if cdeg M c = 7 then 7 else 0) = cdeg M c := by
        intro c; rcases hc_in c with h5 | h6 | h7
        · simp [h5]
        · simp [h6]
        · simp [h7]
      rw [sum_congr rfl (fun c _ => this c), sum_cdeg, h50]
    simp only [sum_add_distrib, sum_ite, sum_const, smul_eq_mul, mul_one, mul_zero, add_zero] at h1' h2'
    change k5 + k6 + k7 = 9 at h1'
    change k5 * 5 + k6 * 6 + k7 * 7 = 50 at h2'
    constructor <;> omega
  rcases hmk with ⟨hm0, hk0⟩ | ⟨hm1, hk1, hsr0, hsc0⟩
  · have hr56 : ∀ r : I, rdeg M r = 5 ∨ rdeg M r = 6 := by
      intro r
      rcases hr_in r with h5 | h6 | h7
      · exact Or.inl h5
      · exact Or.inr h6
      · exfalso
        have hpos : 0 < m7 := card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ r, h7⟩⟩
        omega
    have hc56 : ∀ c : I, cdeg M c = 5 ∨ cdeg M c = 6 := by
      intro c
      rcases hc_in c with h5 | h6 | h7
      · exact Or.inl h5
      · exact Or.inr h6
      · exfalso
        have hpos : 0 < k7 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, h7⟩⟩
        omega
    exact kill_case2 h hr56 hc56 (by omega) (by omega) (by omega)
  · have hr_tight : ∀ r : I, ∑ c ∈ row M r, cdeg M c = fBound (rdeg M r) := by
      intro r
      have h0 := (sum_eq_zero_iff_of_nonneg (fun r' _ => hrSlack_nn r')).mp hsr0 r (mem_univ r)
      have hcast : (∑ c ∈ row M r, (cdeg M c : ℤ)) = ((∑ c ∈ row M r, cdeg M c : ℕ) : ℤ) := by
        push_cast; rfl
      unfold rSlack at h0; rw [hcast] at h0; omega
    have hc_tight : ∀ c : I, ∑ r ∈ col M c, rdeg M r = fBound (cdeg M c) := by
      intro c
      have h0 := (sum_eq_zero_iff_of_nonneg (fun c' _ => hcSlack_nn c')).mp hsc0 c (mem_univ c)
      have hcast : (∑ r ∈ col M c, (rdeg M r : ℤ)) = ((∑ r ∈ col M c, rdeg M r : ℕ) : ℤ) := by
        push_cast; rfl
      unfold cSlack at h0; rw [hcast] at h0; omega
    exact kill_case1 hr_in hc_in hm1 hk1 (by omega) (by omega) (by omega) hr_tight hc_tight

end LeapsInBounds.Proofs.ClassicUnv_Zarankiewicz93
