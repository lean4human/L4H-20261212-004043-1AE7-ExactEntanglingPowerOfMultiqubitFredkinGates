# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact entangling power of multiqubit Fredkin gates

## Original statement

    For each integer $n\ge 3$, let $F_n$ be the Fredkin gate on qubits $A_1,\ldots,A_n$. On a computational basis vector, it swaps the last two bits if the first $n-2$ bits are all one and leaves the vector unchanged otherwise. Extend this action linearly.
    
    Write $[n]=\{1,\ldots,n\}$. For each $i\in[n]$, attach a local auxiliary system $R_i$ of arbitrary positive finite dimension and choose a unit vector $|\psi_i\rangle\in\mathcal H_{A_i}\otimes\mathcal H_{R_i}$. Let
    $
    |\Phi\rangle=(F_n\otimes I_R)\left(\bigotimes_{i=1}^n|\psi_i\rangle\right),
    $
    where $I_R$ is the identity on all auxiliary systems. For each nonempty proper subset $L\subsetneq[n]$, put each $A_iR_i$ on the same side of the cut and write
    $
    \rho_L=\operatorname{Tr}_{(A_iR_i)_{i\notin L}}\!\bigl(|\Phi\rangle\langle\Phi|\bigr),
    \qquad
    S(\rho_L)=-\operatorname{Tr}(\rho_L\log_2\rho_L).
    $
    The trace defining $\rho_L$ is the partial trace over the tensor product of the systems indexed by the complement of $L$. In the entropy formula use $0\log_2 0=0$.
    
    Determine the exact value in ebits of
    $
    K_E(F_n)=\max_{\varnothing\subsetneq L\subsetneq[n]}\ 
              \sup_{(R_i,\,|\psi_i\rangle)_{i=1}^n} S(\rho_L)
    $
    as a function of $n$. The supremum ranges over all the auxiliary dimensions and local unit vectors specified above. Give the exact value for each $n\ge 3$ and prove that it bounds the entropy across every admissible cut and input and is attained by some admissible cut and input.

## Source or original work

    Xinyu Qiu, Zhiwei Song and Lin Chen, Multipartite entangling power by von Neumann entropy, arXiv:2410.15253v1 (2024). Journal publication in Physical Review A 111, 022407 (2025), DOI 10.1103/PhysRevA.111.022407. Section Five, page nine, last sentence of the paragraph following Conjecture Twenty-One. The definition of entangling power is in Section Three, subsection A, page three, Definition Four.

## Definitions and assumptions

    The integer $n$ is at least three. The first $n-2$ physical qubits are controls and the last two are the swap targets. Auxiliary dimensions range independently over the positive integers. The input is a tensor product of unit pure states across the parties $A_iR_i$. The gate acts trivially on the auxiliary systems, and each cut keeps a physical qubit and its own auxiliary system together.
