module

public import LeapsInBounds.Statements.BookRamsey
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic

/-!
# `R(B₂, B₆) ≤ 17`

Suppose a graph `G` on `17` vertices has no red `B₂` (every red edge has at most
`1` red common neighbor) and its complement has no blue `B₆` (every blue edge
has at most `5` blue common neighbors).

Let `d_i` be the red degree of vertex `i`. Counting walks of length two via
Goodman's identity gives
`∑_i (3 d_i² - 44 d_i + 160 + redSlack_i + blueSlack_i) = 0`,
where `redSlack_i = d_i - ∑_{j ~ i} c(i, j) ≥ 0` and
`blueSlack_i = 5(16 - d_i) - ∑_{j ≁ i} c_blue(i, j) ≥ 0`.
Because `∑_{j ~ i} c(i, j)` and `∑_{j ≁ i} c_blue(i, j)` count triangles at `i`
twice, both are even, so whenever `d_i` is odd we have `redSlack_i ≥ 1` and
`blueSlack_i ≥ 1`. Since `3 d² - 44 d + 160 = (d - 8)(3 d - 20)` is `-1` only at
`d = 7` (which is odd, so slack is at least `2`), `0` at `d = 8`, and positive
for all other integers, every vertex has `d_i = 8` and zero slack.

Thus `G` is strongly regular `SRG(17, 8, 1, 6)`: its adjacency matrix `A`
satisfies `A² = 8 I + A + 6 (J - I - A)`. Over `ZMod 3`, `N = A + I` satisfies
`N² = A² + 2 A + I = 9 I + 3 A + 6 (J - I - A) = 0`, so `N` is nilpotent and
has trace `0`. Yet `trace N = 17 = 2 ≠ 0` in `ZMod 3`, a contradiction.
-/

namespace LeapsInBounds.Proofs.ClassicUnv_BookRamsey26

open Finset LeapsInBounds.BookRamsey
open scoped BigOperators

section Helpers

variable (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]

private def a (i j : Fin 17) : ℤ := if G.Adj i j then 1 else 0
private def b (i j : Fin 17) : ℤ := if Gᶜ.Adj i j then 1 else 0
private def d (i : Fin 17) : ℤ := ∑ j, a G i j
private def c (i j : Fin 17) : ℤ := ∑ k, a G i k * a G j k
private def cb (i j : Fin 17) : ℤ := ∑ k, b G i k * b G j k

private lemma a_symm (i j : Fin 17) : a G i j = a G j i := by
  simp [a, G.adj_comm i j]

private lemma b_symm (i j : Fin 17) : b G i j = b G j i := by
  simp [b, Gᶜ.adj_comm i j]

private lemma a_diag (i : Fin 17) : a G i i = 0 := by
  simp [a]

private lemma b_diag (i : Fin 17) : b G i i = 0 := by
  simp [b]

private lemma b_eq (i j : Fin 17) : b G i j = 1 - (if i = j then 1 else 0) - a G i j := by
  by_cases h : i = j
  · subst h; simp [a, b]
  · by_cases e : G.Adj i j <;> simp [a, b, SimpleGraph.compl_adj, h, e]

private lemma sum_b (i : Fin 17) : ∑ j, b G i j = 16 - d G i := by
  simp only [b_eq, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sum_ite_eq, mem_univ, ↓reduceIte, d]
  ring

private lemma count_red (i j : Fin 17) :
    c G i j = (#(univ.filter fun k => G.Adj i k ∧ G.Adj j k) : ℤ) := by
  simp only [c, a, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp_all

private lemma count_blue (i j : Fin 17) :
    cb G i j = (#(univ.filter fun k => Gᶜ.Adj i k ∧ Gᶜ.Adj j k) : ℤ) := by
  simp only [cb, b, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp_all

private lemma cap_red (avoid : ¬ HasBook G 2) {i j : Fin 17} (edge : G.Adj i j) :
    c G i j ≤ 1 := by
  rw [count_red]
  by_contra! h
  have h2 : 2 ≤ #(univ.filter fun k => G.Adj i k ∧ G.Adj j k) := by omega
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq h2
  exact avoid ⟨i, j, edge, s, hcard, fun k hk => (mem_filter.mp (hs hk)).2⟩

private lemma cap_blue (avoid : ¬ HasBook Gᶜ 6) {i j : Fin 17} (edge : Gᶜ.Adj i j) :
    cb G i j ≤ 5 := by
  rw [count_blue]
  by_contra! h
  have h6 : 6 ≤ #(univ.filter fun k => Gᶜ.Adj i k ∧ Gᶜ.Adj j k) := by omega
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq h6
  exact avoid ⟨i, j, edge, s, hcard, fun k hk => (mem_filter.mp (hs hk)).2⟩

private lemma cb_eq_c {i j : Fin 17} (edge : Gᶜ.Adj i j) :
    cb G i j = 15 - d G i - d G j + c G i j := by
  have hne : i ≠ j := edge.1
  have hna : ¬ G.Adj i j := edge.2
  have point (k : Fin 17) : b G i k * b G j k =
      1 - (if k = i then 1 else 0) - (if k = j then 1 else 0) -
      a G i k - a G j k + a G i k * a G j k := by
    by_cases hi : k = i
    · subst k; simp [a, b, SimpleGraph.compl_adj, hne, hne.symm, hna, G.adj_comm j i]
    · by_cases hj : k = j
      · subst k; simp [a, b, SimpleGraph.compl_adj, hne, hne.symm, hna]
      · by_cases e1 : G.Adj i k <;> by_cases e2 : G.Adj j k <;>
          simp [a, b, SimpleGraph.compl_adj, hi, hj, Ne.symm hi, Ne.symm hj, e1, e2]
  simp only [cb, point, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ↓reduceIte, d, c]
  ring

private lemma walk_sum : ∑ i, ∑ j, c G i j = ∑ k, (d G k) ^ 2 := by
  unfold c
  simp_rw [sum_comm (f := fun j k => a G _ k * a G j k), ← mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp_rw [a_symm G _ k]
  rw [← sum_mul, pow_two, d]

/-- Any symmetric zero-diagonal matrix over `Fin 17` has even entry sum. -/
private lemma even_symm_sum (f : Fin 17 → Fin 17 → ℤ)
    (hsym : ∀ j k, f j k = f k j) (hdiag : ∀ j, f j j = 0) :
    2 ∣ ∑ j, ∑ k, f j k := by
  have hsplit : ∑ j : Fin 17, ∑ k : Fin 17, f j k =
      (∑ j : Fin 17, ∑ k ∈ univ.filter (fun k => j < k), f j k) +
      (∑ j : Fin 17, ∑ k ∈ univ.filter (fun k => k < j), f j k) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_union (by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _))]
    have hunion : (univ.filter fun k : Fin 17 => j < k) ∪ (univ.filter fun k => k < j) = univ.erase j := by
      ext k
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun h => by rcases h with h | h <;> [exact ne_of_gt h; exact ne_of_lt h],
             fun h => (lt_or_gt_of_ne h).symm⟩
    rw [hunion, ← sum_erase_add univ (f j) (mem_univ j), hdiag j, add_zero]
  have hswap : (∑ j : Fin 17, ∑ k ∈ univ.filter (fun k => k < j), f j k) =
      (∑ j : Fin 17, ∑ k ∈ univ.filter (fun k => j < k), f j k) := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [hsym k j]
  rw [hsplit, hswap, ← two_mul]
  exact dvd_mul_right 2 _

private def redSlack (i : Fin 17) : ℤ :=
  d G i - ∑ j, a G i j * c G i j

private def blueSlack (i : Fin 17) : ℤ :=
  5 * (16 - d G i) - ∑ j, b G i j * cb G i j

private lemma redSlack_nonneg (avoid : ¬ HasBook G 2) (i : Fin 17) :
    0 ≤ redSlack G i := by
  have h : ∑ j, a G i j * c G i j ≤ ∑ j, a G i j := by
    apply sum_le_sum
    intro j _
    by_cases e : G.Adj i j
    · simp only [a, e, ↓reduceIte, one_mul]
      exact cap_red G avoid e
    · simp [a, e]
  unfold redSlack d
  linarith

private lemma blueSlack_nonneg (avoid : ¬ HasBook Gᶜ 6) (i : Fin 17) :
    0 ≤ blueSlack G i := by
  have h : ∑ j, b G i j * cb G i j ≤ ∑ j, 5 * b G i j := by
    apply sum_le_sum
    intro j _
    by_cases e : Gᶜ.Adj i j
    · simp only [b, e, ↓reduceIte, one_mul, mul_one]
      exact cap_blue G avoid e
    · simp [b, e]
  rw [← mul_sum, sum_b] at h
  unfold blueSlack
  linarith

private lemma redSlack_parity (i : Fin 17) : 2 ∣ (d G i - redSlack G i) := by
  have heq : d G i - redSlack G i = ∑ j, ∑ k, a G i j * a G i k * a G j k := by
    unfold redSlack c
    simp only [sub_sub_cancel, mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  rw [heq]
  exact even_symm_sum (fun j k => a G i j * a G i k * a G j k)
    (fun j k => by rw [a_symm G j k]; ring)
    (fun j => by simp [a_diag])

private lemma blueSlack_parity (i : Fin 17) : 2 ∣ (5 * (16 - d G i) - blueSlack G i) := by
  have heq : 5 * (16 - d G i) - blueSlack G i = ∑ j, ∑ k, b G i j * b G i k * b G j k := by
    unfold blueSlack cb
    simp only [sub_sub_cancel, mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  rw [heq]
  exact even_symm_sum (fun j k => b G i j * b G i k * b G j k)
    (fun j k => by rw [b_symm G j k]; ring)
    (fun j => by simp [b_diag])

private lemma c_diag (i : Fin 17) : c G i i = d G i := by
  unfold c d
  apply sum_congr rfl
  intro k _
  by_cases e : G.Adj i k <;> simp [a, e]

private lemma row_c_split (i : Fin 17) :
    ∑ j, c G i j = d G i + (∑ j, a G i j * c G i j) + ∑ j, b G i j * c G i j := by
  have hpt (j : Fin 17) : c G i j = (if i = j then d G i else 0) + a G i j * c G i j + b G i j * c G i j := by
    by_cases h : i = j
    · subst h; simp [a_diag, b_diag, c_diag]
    · by_cases e : G.Adj i j <;> simp [a, b, SimpleGraph.compl_adj, h, e]
  calc ∑ j, c G i j
      = ∑ j, ((if i = j then d G i else 0) + a G i j * c G i j + b G i j * c G i j) :=
        sum_congr rfl fun j _ => hpt j
    _ = (∑ j, if i = j then d G i else 0) + (∑ j, a G i j * c G i j) + ∑ j, b G i j * c G i j := by
        simp only [sum_add_distrib]
    _ = d G i + (∑ j, a G i j * c G i j) + ∑ j, b G i j * c G i j := by
        simp

private lemma blue_c_sum (i : Fin 17) :
    ∑ j, b G i j * c G i j =
      (∑ j, b G i j * cb G i j) + (d G i - 15) * (16 - d G i) + ∑ j, b G i j * d G j := by
  have hpt (j : Fin 17) :
      b G i j * c G i j = b G i j * cb G i j + b G i j * (d G i - 15) + b G i j * d G j := by
    by_cases e : Gᶜ.Adj i j
    · simp only [b, e, ↓reduceIte, one_mul]
      linarith [cb_eq_c G e]
    · simp [b, e]
  calc ∑ j, b G i j * c G i j
      = ∑ j, (b G i j * cb G i j + b G i j * (d G i - 15) + b G i j * d G j) :=
        sum_congr rfl fun j _ => hpt j
    _ = (∑ j, b G i j * cb G i j) + (∑ j, b G i j * (d G i - 15)) + ∑ j, b G i j * d G j := by
        simp only [sum_add_distrib]
    _ = (∑ j, b G i j * cb G i j) + (d G i - 15) * (16 - d G i) + ∑ j, b G i j * d G j := by
        rw [← sum_mul, sum_b]; ring

private lemma sum_b_d : ∑ i, ∑ j, b G i j * d G j = ∑ j, (16 - d G j) * d G j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [b_symm G _ j]
  rw [← sum_mul, sum_b]

private lemma goodman_identity :
    ∑ i, (3 * (d G i) ^ 2 - 44 * d G i + 160 + redSlack G i + blueSlack G i) = 0 := by
  have hwalk := walk_sum G
  have hred_eq (i : Fin 17) : ∑ j, a G i j * c G i j = d G i - redSlack G i := by
    unfold redSlack; ring
  have hblue_eq (i : Fin 17) : ∑ j, b G i j * cb G i j = 5 * (16 - d G i) - blueSlack G i := by
    unfold blueSlack; ring
  have hr : ∑ i, ∑ j, c G i j =
      ∑ i, (d G i + (d G i - redSlack G i) +
        (5 * (16 - d G i) - blueSlack G i) + (d G i - 15) * (16 - d G i) +
        (16 - d G i) * d G i) := by
    calc ∑ i, ∑ j, c G i j
        = ∑ i, ((d G i + (d G i - redSlack G i) +
            (5 * (16 - d G i) - blueSlack G i) + (d G i - 15) * (16 - d G i)) +
            ∑ j, b G i j * d G j) := by
          apply sum_congr rfl
          intro i _
          rw [row_c_split, blue_c_sum, hred_eq, hblue_eq]
          ring
      _ = (∑ i, (d G i + (d G i - redSlack G i) + (5 * (16 - d G i) - blueSlack G i) +
            (d G i - 15) * (16 - d G i))) + ∑ i, ∑ j, b G i j * d G j := by
          rw [sum_add_distrib]
      _ = (∑ i, (d G i + (d G i - redSlack G i) + (5 * (16 - d G i) - blueSlack G i) +
            (d G i - 15) * (16 - d G i))) + ∑ i, (16 - d G i) * d G i := by
          rw [sum_b_d]
      _ = _ := by rw [← sum_add_distrib]
  rw [hwalk] at hr
  have hsub : ∑ i, ((d G i) ^ 2 - (d G i + (d G i - redSlack G i) +
      (5 * (16 - d G i) - blueSlack G i) + (d G i - 15) * (16 - d G i) +
      (16 - d G i) * d G i)) = 0 := by
    rw [sum_sub_distrib, hr, sub_self]
  convert hsub using 1
  apply sum_congr rfl
  intro i _
  ring

private lemma term_nonneg (hr : ¬ HasBook G 2) (hb : ¬ HasBook Gᶜ 6) (i : Fin 17) :
    0 ≤ 3 * (d G i) ^ 2 - 44 * d G i + 160 + redSlack G i + blueSlack G i := by
  have hrs := redSlack_nonneg G hr i
  have hbs := blueSlack_nonneg G hb i
  have hpr := redSlack_parity G i
  have hpb := blueSlack_parity G i
  by_cases h7 : d G i = 7
  · rw [h7] at hpr hpb ⊢
    obtain ⟨kr, hkr⟩ := hpr
    obtain ⟨kb, hkb⟩ := hpb
    omega
  · have hfac : 3 * (d G i) ^ 2 - 44 * d G i + 160 = (d G i - 8) * (3 * d G i - 20) := by ring
    rw [hfac]
    have hpoly : 0 ≤ (d G i - 8) * (3 * d G i - 20) := by
      by_cases h8 : d G i ≥ 8
      · nlinarith
      · have hle6 : d G i ≤ 6 := by omega
        nlinarith
    linarith

private lemma saturation (hr : ¬ HasBook G 2) (hb : ¬ HasBook Gᶜ 6) :
    (∀ i, d G i = 8) ∧
    (∀ i j, G.Adj i j → c G i j = 1) ∧
    (∀ i j, Gᶜ.Adj i j → c G i j = 6) := by
  have hzero : ∀ i : Fin 17,
      3 * (d G i) ^ 2 - 44 * d G i + 160 + redSlack G i + blueSlack G i = 0 := fun i =>
    (sum_eq_zero_iff_of_nonneg (fun j _ => term_nonneg G hr hb j)).mp
      (goodman_identity G) i (mem_univ i)
  have hdeg : ∀ i, d G i = 8 := by
    intro i
    have hz := hzero i
    have hrs := redSlack_nonneg G hr i
    have hbs := blueSlack_nonneg G hb i
    have hpr := redSlack_parity G i
    have hpb := blueSlack_parity G i
    by_cases h7 : d G i = 7
    · rw [h7] at hz hpr hpb
      obtain ⟨kr, hkr⟩ := hpr
      obtain ⟨kb, hkb⟩ := hpb
      omega
    · have hfac : 3 * (d G i) ^ 2 - 44 * d G i + 160 = (d G i - 8) * (3 * d G i - 20) := by ring
      rw [hfac] at hz
      by_contra hne8
      have hpos : 0 < (d G i - 8) * (3 * d G i - 20) := by
        by_cases hgt : d G i ≥ 9
        · nlinarith
        · have hle6 : d G i ≤ 6 := by omega
          nlinarith
      linarith
  have hslack0 : ∀ i, redSlack G i = 0 ∧ blueSlack G i = 0 := by
    intro i
    have hz := hzero i
    rw [hdeg i] at hz
    have hrs := redSlack_nonneg G hr i
    have hbs := blueSlack_nonneg G hb i
    omega
  refine ⟨hdeg, ?_, ?_⟩
  · intro i j hij
    have hrs0 := (hslack0 i).1
    have hsum : ∑ k, a G i k * (1 - c G i k) = 0 := by
      have : ∑ k, a G i k * (1 - c G i k) = redSlack G i := by
        unfold redSlack d
        simp only [mul_sub, mul_one, sum_sub_distrib]
      rw [this, hrs0]
    have hnn : ∀ k : Fin 17, 0 ≤ a G i k * (1 - c G i k) := by
      intro k
      by_cases e : G.Adj i k
      · simp only [a, e, ↓reduceIte, one_mul]; linarith [cap_red G hr e]
      · simp [a, e]
    have hj := (sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).mp hsum j (mem_univ j)
    simp only [a, hij, ↓reduceIte, one_mul] at hj
    linarith
  · intro i j hij
    have hbs0 := (hslack0 i).2
    have hsum : ∑ k, b G i k * (5 - cb G i k) = 0 := by
      have : ∑ k, b G i k * (5 - cb G i k) = blueSlack G i := by
        unfold blueSlack
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_b]
        ring
      rw [this, hbs0]
    have hnn : ∀ k : Fin 17, 0 ≤ b G i k * (5 - cb G i k) := by
      intro k
      by_cases e : Gᶜ.Adj i k
      · simp only [b, e, ↓reduceIte, one_mul]; linarith [cap_blue G hb e]
      · simp [b, e]
    have hj := (sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).mp hsum j (mem_univ j)
    simp only [b, hij, ↓reduceIte, one_mul] at hj
    have hcb := cb_eq_c G hij
    rw [hdeg i, hdeg j] at hcb
    linarith

private lemma obstruction (hr : ¬ HasBook G 2) (hb : ¬ HasBook Gᶜ 6) : False := by
  obtain ⟨hdeg, hred, hblue⟩ := saturation G hr hb
  let A : Matrix (Fin 17) (Fin 17) ℤ := Matrix.of (a G)
  let M : Matrix (Fin 17) (Fin 17) ℤ := A + (1 : Matrix (Fin 17) (Fin 17) ℤ)
  have hAsq (i j : Fin 17) : (A * A) i j = c G i j := by
    rw [Matrix.mul_apply]
    simp only [A, Matrix.of_apply, c]
    apply sum_congr rfl
    intro k _
    rw [a_symm G k j]
  have hMsq (i j : Fin 17) : (M * M) i j =
      if i = j then 9 else if G.Adj i j then 3 else 6 := by
    have hexp : M * M = A * A + (2 : ℤ) • A + 1 := by
      simp only [M, add_mul, mul_add, mul_one, one_mul]
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hAsq, A,
      Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [c_diag, hdeg, a_diag]
      simp
    · by_cases e : G.Adj i j
      · rw [hred i j e]
        simp [hij, a, e]
      · have hec : Gᶜ.Adj i j := ⟨hij, e⟩
        rw [hblue i j hec]
        simp [hij, a, e]
  let N : Matrix (Fin 17) (Fin 17) (ZMod 3) := M.map (Int.castRingHom (ZMod 3))
  have hnil : IsNilpotent N := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    change M.map _ * M.map _ = 0
    rw [← Matrix.map_mul]
    ext i j
    simp only [Matrix.map_apply, hMsq, Matrix.zero_apply]
    split_ifs <;> decide
  have htr : Matrix.trace N = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have hdiag (i : Fin 17) : N i i = 1 := by
    change ((M i i : ℤ) : ZMod 3) = 1
    have hMii : M i i = 1 := by
      simp [M, A, a_diag]
    rw [hMii]
    simp
  have htr17 : Matrix.trace N = (17 : ZMod 3) := by
    simp only [Matrix.trace, Matrix.diag, hdiag, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rfl
  rw [htr17] at htr
  exact absurd htr (by decide)

end Helpers

/-- `R(B₂, B₆) ≤ 17`: every 2-coloring of `K₁₇` contains a red `B₂` or a blue `B₆`. -/
public theorem upper : UpperBound 2 6 17 := by
  classical
  intro G
  by_contra! h
  exact obstruction G h.1 h.2

end LeapsInBounds.Proofs.ClassicUnv_BookRamsey26
