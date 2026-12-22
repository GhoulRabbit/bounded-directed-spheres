# Bounded directed spheres in Borel graphs with universal connectivity

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-12 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/bounded-directed-spheres/tree/22171431cfa95b80aae24a2fe2dd0c9999a1fd11)

[Paper page](https://ghoulrabbit.github.io/bounded-directed-spheres/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Directed sphere growth and hyperfiniteness

When do bounded directed spheres force hyperfinite weak connectivity? How small can the spheres be in a counterexample to Wei Dai’s Tianyuan Problem 44?

For d ≥ 2 distinct neighbors in each direction, let k₊ and k₋ cap the numbers of endpoints of walks of exactly n steps in each direction for every vertex and n. Universal countable Borel connectivity is possible exactly if min(k₊, k₋) ≥ 2d+1 and max(k₊, k₋) ≥ 3d. Outside this region the underlying graph has at most quadratic growth. A cap strictly below 2d in either direction even forces linear growth. At the threshold there are acyclic examples on Cantor space, realized by homeomorphisms. The two-generator example requires only five forward and six backward endpoints. The proof bounds irreversible crossings of a finite cut by its outward boundary.

[Wei Dai, Problem 44, section 13](https://arxiv.org/pdf/2507.03972#page=13) · [Bernshteyn and Yu, Corollary 1.16](https://arxiv.org/abs/2302.04727) · [Oyakawa on partial maps](https://arxiv.org/abs/2609.34068)

## 有向图的球面增长与超有限性

Wei Dai 的天元第 44 题中，入度有界且出邻域多项式增长能否推出超有限性？正则有向图的临界值是多少？

每点各有 d 个不同入邻居和出邻居，d ≥ 2。把恰走 n 步的正反向端点数统一限制在 k₊ 与 k₋ 以内。存在弱连通关系普适的例子，当且仅当两上界的最小值至少为 2d+1、最大值至少为 3d。其余范围内无向球至多二次增长，任一方向低于 2d 时至多线性增长。两种增长阶均可达到。两个康托空间同胚即可达到正向 5、反向 6 的临界反例，且没有有向环。

## Formal verification

Lean proves the quadratic growth implications for permutation presentations, including the finite-cut argument. At d = 2 it verifies the example with caps (5,6), no directed cycles, and the encoded orbit relation of an arbitrary pair of permutations. The uncolored matching decomposition, higher-degree construction, and Borel, topological and measured statements are in the paper.

Lean 4.19.0 rebuilt all 20 modules in an empty object directory. The verification record reports the axiom dependencies of 169 declarations. [Main file](lean/SphereMain.lean) · [Scope and reproduction](lean/README.md)

## Acknowledgment

I asked for sharp answers to open problems and formal checks. Astra, an AI assistant from OpenAI, helped develop and check the initial manuscript. For this revision Astra proved the cut inequality, built the sharp examples, checked the literature and wrote the text and Lean proofs. The model belonged to the GPT-6 family.

## Citation

Zirun Nie. Bounded directed spheres in Borel graphs with universal connectivity. Preprint, version 2, 2026-12-12. https://ghoulrabbit.github.io/bounded-directed-spheres/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/bounded-directed-spheres/tree/22171431cfa95b80aae24a2fe2dd0c9999a1fd11).
