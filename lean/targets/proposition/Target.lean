import Mathlib.Order.Monotone.Basic

/-- The zero-indexed complementary pairs in Kimberling–Moses Conjecture 6. -/
structure KimberlingMosesSixPair (h k : ℕ) (a b : ℕ → ℕ) : Prop where
  a_mono : StrictMono a
  b_mono : StrictMono b
  a_pos : ∀ n : ℕ, 0 < a n
  b_pos : ∀ n : ℕ, 0 < b n
  disjoint : ∀ i j : ℕ, a i ≠ b j
  covers : ∀ x : ℕ, 0 < x → (∃ i : ℕ, a i = x) ∨ (∃ j : ℕ, b j = x)
  b_zero : b 0 = 1
  equation : ∀ n : ℕ, a n = b (h * n) + b (k * h * n)

/-- The lag printed in the last displayed formula of Conjecture 6. -/
def kimberlingMosesSixLag (h k : ℕ) : ℕ :=
  (k + 2) * h * k + h - 5

/-- The displayed recurrence for b in §3, p. 8, expressed by adding the last term
to both sides. The index t corresponds to n = t + m + 1. -/
def wishpool_target_prop : Prop :=
  ∀ h k : ℕ, 2 ≤ h → 2 ≤ k →
    ∀ a b : ℕ → ℕ, KimberlingMosesSixPair h k a b →
      ∀ t : ℕ, b (t + kimberlingMosesSixLag h k + 1) + b t =
        b (t + kimberlingMosesSixLag h k) + b (t + 1)
