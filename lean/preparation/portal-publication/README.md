# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Benedito–Sierra geometric three-tangle ansatz (Equation 15)

## Original statement

    Consider a normalized pure three-qubit state in canonical form
    $$
    |\psi\rangle=\lambda_0|000\rangle+\lambda_1 e^{i\phi}|100\rangle+
    \lambda_2|101\rangle+\lambda_3|110\rangle+\lambda_4|111\rangle.
    $$
    For each qubit $I\in\{A,B,C\}$, let $\rho_I$ be the reduced density matrix obtained by tracing the other two qubits out of $|\psi\rangle\langle\psi|$. Write $\rho_I=(\mathbf{1}+\mathbf{b}_I\cdot\boldsymbol{\sigma})/2$ in terms of the Pauli matrices, and define $r_I=\|\mathbf{b}_I\|_2$ and $\mathbf{r}=(r_A,r_B,r_C)$. Let $V_{\mathrm{line}}=\{(t,t,t):t\in\mathbb{R}\}$ and let $d(\mathbf{r},V_{\mathrm{line}})$ be the Euclidean distance to this line. The three-tangle is $\tau(\psi)=4|\operatorname{Hdet}(t_{ijk})|=4\lambda_0^2\lambda_4^2$, where $t_{ijk}$ are the eight complex amplitudes and $\operatorname{Hdet}$ is Cayley's $2\times2\times2$ hyperdeterminant.
    
    Does there exist a single function $F:\mathbb{R}^3\to\mathbb{R}$ with $F(\mathbf{r})\ge 0$ everywhere such that, for every normalized canonical state in the GHZ class excluding type 5,
    $$
    \tau(\psi)=1-\frac{r_A^2+r_B^2+r_C^2}{3}
    -d(\mathbf{r},V_{\mathrm{line}})F(\mathbf{r})?
    $$

## Source or original work

    Alfred Benedito and Germán Sierra, Visualizing Three-Qubit Entanglement, arXiv:2505.23638v2 (30 May 2025). § III, “Geometry of the Tangle”, p. 7, Eq. (15) and the immediately following restriction. See § II, p. 3, Eqs. (3)–(5), pp. 4–5, GHZ classification, § III, p. 5, Eq. (10), and Appendix B, p. 17, Eq. (B9).

## Definitions and assumptions

    The coefficients satisfy $0\le\lambda_j\le1$ for $j=0,\ldots,4$, $\sum_{j=0}^4\lambda_j^2=1$, and $0\le\phi\le\pi$. The GHZ condition is $\lambda_0\lambda_4\ne0$. Set $\mu_j=\lambda_j^2$ and $\Delta=|\lambda_1\lambda_4e^{i\phi}-\lambda_2\lambda_3|^2$. The five Acín invariants are
    $$
    \begin{aligned}
    J_1&=\Delta,& J_2&=\mu_0\mu_2,& J_3&=\mu_0\mu_3,\\
    J_4&=\mu_0\mu_4,& J_5&=\mu_0(\Delta+\mu_2\mu_3-\mu_1\mu_4).
    \end{aligned}
    $$
    Type 5 means that all five $\lambda_j$ and all five $J_k$ are nonzero. The universal assertion ranges over the GHZ states for which this type-5 predicate fails.
