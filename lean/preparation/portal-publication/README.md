# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact entangling power of multiqubit Fredkin gates

## Original statement

    For each integer $n\ge 3$, let $F_n$ be the Fredkin gate on qubits $A_1,\ldots,A_n$. On a computational basis vector, it swaps the last two bits if the first $n-2$ bits are all one and leaves the vector unchanged otherwise. Extend this action linearly.
    
    Write $[n]=\{1,\ldots,n\}$. For each $i\in[n]$, attach a local auxiliary system $R_i$ of arbitrary positive finite dimension and choose a unit vector $|\psi_i\rangle\in\mathcal H_{A_i}\otimes\mathcal H_{R_i}$. Let
    $$
    |\Phi\rangle=(F_n\otimes I_R)\left(\bigotimes_{i=1}^n|\psi_i\rangle\right),
    $$
    where $I_R$ is the identity on all auxiliary systems. For each nonempty proper subset $L\subsetneq[n]$, put each $A_iR_i$ on the same side of the cut and write
    $$
    \rho_L=\operatorname{Tr}_{(A_iR_i)_{i\notin L}}\!\bigl(|\Phi\rangle\langle\Phi|\bigr),
    \qquad
    S(\rho_L)=-\operatorname{Tr}(\rho_L\log_2\rho_L).
    $$
    The trace defining $\rho_L$ is the partial trace over the tensor product of the systems indexed by the complement of $L$. In the entropy formula use $0\log_2 0=0$.
    
    Determine the exact value in ebits of
    $$
    K_E(F_n)=\max_{\varnothing\subsetneq L\subsetneq[n]}\ 
              \sup_{(R_i,\,|\psi_i\rangle)_{i=1}^n} S(\rho_L)
    $$
    as a function of $n$. The supremum ranges over all the auxiliary dimensions and local unit vectors specified above. Give the exact value for each $n\ge 3$ and prove that it bounds the entropy across every admissible cut and input and is attained by some admissible cut and input.

## Source or original work

    Xinyu Qiu, Zhiwei Song and Lin Chen, Multipartite entangling power by von Neumann entropy, arXiv:2410.15253v1 (2024). Journal publication in Physical Review A 111, 022407 (2025), DOI 10.1103/PhysRevA.111.022407. Section Five, page nine, last sentence of the paragraph following Conjecture Twenty-One. The definition of entangling power is in Section Three, subsection A, page three, Definition Four.

## Definitions and assumptions

    The integer $n$ is at least three. The first $n-2$ physical qubits are controls and the last two are the swap targets. Auxiliary dimensions range independently over the positive integers. The input is a tensor product of unit pure states across the parties $A_iR_i$. The gate acts trivially on the auxiliary systems, and each cut keeps a physical qubit and its own auxiliary system together.

## Source attribution

Authors: Xinyu Qiu, Zhiwei Song, Lin Chen

Location: Section Five, page nine, last sentence of the paragraph following Conjecture Twenty-One. The definition of entangling power is in Section Three, subsection A, page three, Definition Four.
第五节第九页，猜想二十一之后一段的末句。纠缠能力见第三节甲小节第三页定义四。

Qiu, Song and Chen determined the three-qubit value, calculated three symmetry classes of cuts for four qubits, and bounded the value for the remaining class. Their attainment result appears in Proposition Nine. Trureturing later exhibited an admissible four-qubit input producing more than two ebits across the remaining class of cuts.
Qiu、Song 与 Chen 确定了三量子比特的值，计算了四量子比特切分的三个对称类型，并给出剩余类型的上下界。原文命题九证明极值可达。Trureturing 随后给出一个合格的四量子比特输入，在剩余类型的切分上生成超过两个 ebit 的纠缠。

Previous manuscript commit: `860e1cadfe925352d03c4300f5827eefe7e3704d`

## 中文题面

对每个整数 $n\ge 3$，设 $F_n$ 是作用于量子比特 $A_1,\ldots,A_n$ 的 Fredkin 门。在计算基上，若前 $n-2$ 个比特全为一，该门交换最后两个比特，其余计算基向量保持原样。将这一作用线性延拓。

记 $[n]=\{1,\ldots,n\}$。对每个 $i\in[n]$，引入维数为任意正整数的局部辅助系统 $R_i$，并选取单位向量 $|\psi_i\rangle\in\mathcal H_{A_i}\otimes\mathcal H_{R_i}$。令
$$
|\Phi\rangle=(F_n\otimes I_R)\left(\bigotimes_{i=1}^n|\psi_i\rangle\right),
$$
其中 $I_R$ 是所有辅助系统上的恒等算符。对每个非空真子集 $L\subsetneq[n]$，将 $A_i$ 与对应的 $R_i$ 放在二分割的同一侧，记
$$
\rho_L=\operatorname{Tr}_{(A_iR_i)_{i\notin L}}\!\bigl(|\Phi\rangle\langle\Phi|\bigr),
\qquad
S(\rho_L)=-\operatorname{Tr}(\rho_L\log_2\rho_L).
$$
计算 $\rho_L$ 时，对 $L$ 的补集所对应系统的张量积取偏迹。熵公式采用约定 $0\log_2 0=0$。

确定下式随 $n$ 变化的精确值，单位为 ebit。
$$
K_E(F_n)=\max_{\varnothing\subsetneq L\subsetneq[n]}\ 
          \sup_{(R_i,\,|\psi_i\rangle)_{i=1}^n} S(\rho_L).
$$
上确界遍及上述所有辅助维数和局部单位向量。给出每个 $n\ge 3$ 的精确值，证明任意合格切分和输入的纠缠熵均不超过该值，并且某个合格切分与输入达到该值。
