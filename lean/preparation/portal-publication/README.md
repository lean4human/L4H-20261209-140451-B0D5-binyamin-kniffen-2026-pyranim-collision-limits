# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Subexponential decay of the Pyranim game-isomorphism probability

## Original statement

    For each width $n\ge 1$, let $\mathcal T_n$ be the finite set of all stable Pyranim positions of width $n$. Write $X\simeq Y$ for game isomorphism. Let $p_n$ be the probability of $X\simeq Y$ when $X$ and $Y$ are drawn independently and uniformly from $\mathcal T_n$. Let $q_n$ be the probability of the same event when the ordered pair $(X,Y)$ is drawn uniformly from the pairs of distinct positions in $\mathcal T_n$.
    
    Do both probabilities decay to zero subexponentially as $n\to\infty$ through all positive integer widths? The target is
    
    $$
    \lim_{n\to\infty}p_n^{1/n}=1,\qquad \lim_{n\to\infty}p_n=0,\qquad
    \lim_{n\to\infty}q_n^{1/n}=1,\qquad \lim_{n\to\infty}q_n=0.
    $$

## Source or original work

    Yoav Binyamin and Evan Kniffen, Enumerating Pyranim Isomorphisms, arXiv:2611.16153v1 (2026). Section 5.3, item 4, p. 15, from “Moreover, what is the probability” through “the subexponential decay of this probability”.

## Definitions and assumptions

    The chips are the nonempty intervals $[i,j]$ with $1\le i\le j\le n$, ordered by inclusion. A stable position is an order ideal of these chips. The population includes the empty position and positions with missing bottom chips. A chip in the position is visible if it has at most one of the two possible immediate upper chips $[i-1,j]$ and $[i,j+1]$ present. A legal move plays a visible chip and deletes it along with every surviving interval that contains it. Game isomorphism means there is a bijection between the sets of distinct legal successors that pairs game-isomorphic positions recursively.
    
    The source says “two randomly selected game states” without choosing whether to replace the first draw. The two uniform sampling rules above make both interpretations explicit. For $n\ge 1$, the rule for $q_n$ is equivalent to conditioning the draws for $p_n$ on $X\ne Y$. The Lean limits use the natural-number index with its at-top filter, which ignores the value at width zero.
