import Target

-- The residues from Theorem 3 and Corollary 4 fill complementary parts of a 21-block.
private def aResidue (r : ℕ) : ℕ :=
  if r = 0 then 2 else if r = 1 then 10 else 17

private def bResidue (r : ℕ) : ℕ :=
  if r = 0 then 1 else if r ≤ 7 then r + 2 else if r ≤ 13 then r + 3 else r + 4

private def a22 (n : ℕ) : ℕ := 21 * (n / 3) + aResidue (n % 3)

private def b22 (n : ℕ) : ℕ := 21 * (n / 18) + bResidue (n % 18)

private theorem aBounds (n : ℕ) : 21 * (n / 3) < a22 n ∧ a22 n ≤ 21 * (n / 3 + 1) := by
  unfold a22 aResidue
  split <;> (try split) <;> omega

private theorem bBounds (n : ℕ) : 21 * (n / 18) < b22 n ∧ b22 n ≤ 21 * (n / 18 + 1) := by
  unfold b22 bResidue
  split <;> (try split) <;> (try split) <;> omega

private theorem aAt (q r : ℕ) (hr : r < 3) : a22 (3 * q + r) = 21 * q + aResidue r := by
  unfold a22
  rw [show (3 * q + r) / 3 = q by omega, show (3 * q + r) % 3 = r by omega]

private theorem bAt (q r : ℕ) (hr : r < 18) : b22 (18 * q + r) = 21 * q + bResidue r := by
  unfold b22
  rw [show (18 * q + r) / 18 = q by omega, show (18 * q + r) % 18 = r by omega]

private theorem aIncreasing : StrictMono a22 := by
  intro i j hij
  rcases lt_or_eq_of_le (show i / 3 ≤ j / 3 by omega) with hq | hq
  · have hi := (aBounds i).2
    have hj := (aBounds j).1
    omega
  · have hr : i % 3 < j % 3 := by omega
    unfold a22 aResidue
    rw [hq]
    split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem bIncreasing : StrictMono b22 := by
  intro i j hij
  rcases lt_or_eq_of_le (show i / 18 ≤ j / 18 by omega) with hq | hq
  · have hi := (bBounds i).2
    have hj := (bBounds j).1
    omega
  · have hr : i % 18 < j % 18 := by omega
    unfold b22 bResidue
    rw [hq]
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem disjoint22 (i j : ℕ) : a22 i ≠ b22 j := by
  intro heq
  have ha := aBounds i
  have hb := bBounds j
  have hq : i / 3 = j / 18 := by omega
  unfold a22 b22 aResidue bResidue at heq
  rw [hq] at heq
  split at heq <;> (try split at heq) <;> (try split at heq) <;> (try split at heq) <;> (try split at heq) <;> omega

private theorem covers22 (x : ℕ) (hx : 0 < x) :
    (∃ i : ℕ, a22 i = x) ∨ (∃ j : ℕ, b22 j = x) := by
  let q := (x - 1) / 21
  let s := (x - 1) % 21 + 1
  have hs : 1 ≤ s ∧ s ≤ 21 := by dsimp [s]; omega
  have hx' : 21 * q + s = x := by dsimp [q, s]; omega
  rcases (show s = 1 ∨ s = 2 ∨ (3 ≤ s ∧ s ≤ 9) ∨ s = 10 ∨
      (11 ≤ s ∧ s ≤ 16) ∨ s = 17 ∨ 18 ≤ s by omega) with
    h | h | h | h | h | h | h
  · right
    refine ⟨18 * q + 0, ?_⟩
    rw [bAt q 0 (by decide)]
    simpa [bResidue, h] using hx'
  · left
    refine ⟨3 * q + 0, ?_⟩
    rw [aAt q 0 (by decide)]
    simpa [aResidue, h] using hx'
  · right
    refine ⟨18 * q + (s - 2), ?_⟩
    rw [bAt q (s - 2) (by omega)]
    have hr : bResidue (s - 2) = s := by
      simp [bResidue, show s - 2 ≠ 0 by omega, show s - 2 ≤ 7 by omega]
      omega
    rwa [hr]
  · left
    refine ⟨3 * q + 1, ?_⟩
    rw [aAt q 1 (by decide)]
    simpa [aResidue, h] using hx'
  · right
    refine ⟨18 * q + (s - 3), ?_⟩
    rw [bAt q (s - 3) (by omega)]
    have hr : bResidue (s - 3) = s := by
      simp [bResidue, show s - 3 ≠ 0 by omega, show ¬ s - 3 ≤ 7 by omega,
        show s - 3 ≤ 13 by omega]
      omega
    rwa [hr]
  · left
    refine ⟨3 * q + 2, ?_⟩
    rw [aAt q 2 (by decide)]
    simpa [aResidue, h] using hx'
  · right
    refine ⟨18 * q + (s - 4), ?_⟩
    rw [bAt q (s - 4) (by omega)]
    have hr : bResidue (s - 4) = s := by
      simp [bResidue, show s - 4 ≠ 0 by omega, show ¬ s - 4 ≤ 7 by omega,
        show ¬ s - 4 ≤ 13 by omega]
      omega
    rwa [hr]

private theorem aShift (q n : ℕ) : a22 (3 * q + n) = a22 n + 21 * q := by
  unfold a22
  rw [show (3 * q + n) / 3 = q + n / 3 by omega,
    show (3 * q + n) % 3 = n % 3 by omega]
  omega

private theorem bShift (q n : ℕ) : b22 (18 * q + n) = b22 n + 21 * q := by
  unfold b22
  rw [show (18 * q + n) / 18 = q + n / 18 by omega,
    show (18 * q + n) % 18 = n % 18 by omega]
  omega

private theorem equation22 (n : ℕ) : a22 n = b22 (2 * n) + b22 (2 * 2 * n) := by
  let q := n / 9
  let r := n % 9
  have hn : n = 9 * q + r := by dsimp [q, r]; omega
  have hr : r < 9 := by dsimp [r]; omega
  have small : a22 r = b22 (2 * r) + b22 (2 * 2 * r) :=
    (by decide : ∀ i : Fin 9, a22 i = b22 (2 * (i : ℕ)) + b22 (2 * 2 * (i : ℕ))) ⟨r, hr⟩
  rw [show n = 3 * (3 * q) + r by omega, aShift,
    show 2 * (3 * (3 * q) + r) = 18 * q + 2 * r by omega,
    show 2 * 2 * (3 * (3 * q) + r) = 18 * (2 * q) + 2 * 2 * r by omega,
    bShift, bShift, small]
  omega

private theorem pair22 : KimberlingMosesSixPair 2 2 a22 b22 :=
  ⟨aIncreasing, bIncreasing,
    fun n => (Nat.zero_le _).trans_lt (aBounds n).1,
    fun n => (Nat.zero_le _).trans_lt (bBounds n).1,
    disjoint22, covers22, by decide, equation22⟩

/-- For h = k = 2 the printed lag is 13. At n = 19 the two sides are 24 and 23. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have recurrence := claim 2 2 (by decide) (by decide) a22 b22 pair22 5
  have fails : b22 19 + b22 5 ≠ b22 18 + b22 6 := by decide
  exact fails recurrence
