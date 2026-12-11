# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can the order bound for modified Bessel concavity be lowered?

## Original statement

    Part c of Theorem Four gives strict $(p,q)$-concavity of the modified Bessel function of the second kind $u\mapsto K_\nu(u)$ on $(0,\infty)$ whenever $p\ge 0$, $q<0$ and $|\nu|\ge -p/q$. Do there exist real $p,q,\nu$ with $p\ge 0$, $q<0$ and $|\nu|<-p/q$ such that, for every pair of distinct positive real numbers $x,y$ and every real $\lambda\in(0,1)$,
    $$
    K_\nu\!\left(M_p^\lambda(x,y)\right)>M_q^\lambda\!\left(K_\nu(x),K_\nu(y)\right)?
    $$
    This is the strict mean inequality. At $x=y$ or $\lambda\in\{0,1\}$ the two sides agree.

## Source or original work

    Árpád Baricz, Saminathan Ponnusamy, and Matti Vuorinen. Functional inequalities for modified Bessel functions. Expositiones Mathematicae 29, issue 4 (2011), pages 399–414. DOI 10.1016/j.exmath.2011.07.001. Section Five, Question Four, second sentence, on part c of Theorem Four, printed page twelve. Theorem Four is on printed page nine. The integral is on printed page two, and the weighted means and their convexity inequality are on printed page seven.

## Definitions and assumptions

    For every real order $\nu$ and every real $u>0$, write
    $$
    K_\nu(u)=\int_0^\infty e^{-u\cosh t}\cosh(\nu t)\,dt.
    $$
    For positive real $x,y$, real $r$ and $\lambda\in[0,1]$, the weighted power mean is
    $$
    M_r^\lambda(x,y)=
    \begin{cases}
    \bigl(\lambda x^r+(1-\lambda)y^r\bigr)^{1/r},&r\ne 0,\\
    x^\lambda y^{1-\lambda},&r=0.
    \end{cases}
    $$
    The weight $\lambda$ belongs to the first argument in both branches, as in the weighted quasi-arithmetic mean definition.
