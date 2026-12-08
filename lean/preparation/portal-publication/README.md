# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling–Moses Conjecture 6 on the recurrence for the complementary sequence b

## Original statement

    Set $m=(k+2)hk+h-5$. Does the recurrence
    
    $$
    b_n=b_{n-1}+b_{n-m}-b_{n-m-1}
    $$
    
    hold for every integer $n\ge m+1$ for every admissible pair $(a,b)$?

## Source or original work

    Clark Kimberling and Peter J. C. Moses, Complementary Equations with Advanced Subscripts, Journal of Integer Sequences 24 (2021), Article 21.3.3. Section 3, p. 8, Conjecture 6, final displayed recurrence for b.

## Definitions and assumptions

    The parameters $h,k$ are integers with $h\ge2$ and $k\ge2$. The sequences $a=(a_n)_{n\ge0}$ and $b=(b_n)_{n\ge0}$ are strictly increasing and take positive integer values. Every positive integer occurs in exactly one of the two sequences. Assume $b_0=1$ and $a_n=b_{hn}+b_{khn}$ for every integer $n\ge0$. In particular, $a_0=2$.
