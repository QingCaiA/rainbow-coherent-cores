# A canonical obstruction to layered rainbow graphs

[中文成果说明](README.zh-CN.md) · [Paper and proofs](PAPER.md) · [Theorem map](CLAIMS.md) · [Related work and limits](PRIORITY.md) · [Lean transcript](verification/check.txt)

**A finite deletion test characterizes rainbow representations in the layered colourings used at scale $k^{5/4}$.** The terminal vertex set is independent of all deletion choices. A nonempty terminal set gives an upper bound for any fixed target and the exact order $\Theta_H(k^{5/4})$ when one vertex meets all cycles.

![Forced labels propagating through arbitrarily many connectors](relay.svg)

The red arrows are forced assignments of a primary colour. The terminal vertex cannot accept that colour. This proves the exact order for an unbounded family missed by the earlier local tests. Even when every target caught by those tests is exempt, requiring an empty terminal set on every rainbow subgraph still costs order $k^{5/4}$.

[Wu and Yan's problem](https://arxiv.org/pdf/2309.05606v1#page=2) prescribes the size of each labelled colour class of a complete graph. The question concerns the least start at which all larger sizes and all legal vectors allow avoidance of a globally rainbow copy. The new equivalence concerns a structural relaxation of the colourings. An arbitrary representation need not realize specified quotas.

### Seven scales, with a one-sided guarantee

The [first failing test](Rainbow/Seven88.lean#L70) gives an upper envelope for every finite cyclic graph. The rule uses induced density, two successive tests on triangle incidences, deletion by a matching of colour symbols, cycle transversals and consistent marks. Separate tests need not use the same host colouring. [The upper bound](Rainbow/Seven88.lean#L105) and [lower-bound criterion](Rainbow/Seven88.lean#L109) meet for every graph of degeneracy at most two attaining $2m-3$ edges on $m\ge5$ vertices, using the earlier classification. The [feedback case and the new family](Rainbow/Applications88.lean#L35) provide further exact results.

The scalar index can overestimate the true threshold. The [diagnostics](verification/examples.json) include the three-pole example of the [defect paper](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3), where an existing stronger theorem gives linear growth. The seven scales are inherited. This work neither concludes the general classification nor bounds the total number of possible orders.

### Verification

Use Python 3.10 or later, Git, Lean 4.19.0 and the exact packages locked in [lake-manifest.json](lake-manifest.json). From a fresh checkout run

~~~sh
lake exe cache get
python verify.py --jobs 2
python inspect_graph.py --check
~~~

An existing checkout of all nine pinned packages with their Lean build outputs can be used with `python verify.py --packages PATH_TO_PACKAGES --jobs 2` instead of downloading a cache. The default worker count is one. Each Lean invocation uses a single thread. Run `python verify.py --record` to replace the transcript after a successful build. The checked-in verifier builds the complete project in a new temporary directory. The first stage has 144 pinned modules. The second stage has 23 modules, including the seven additional modules from the long-chain paper and the library entry point.

**Recorded run.** We resumed at the stage boundary after a development audit found compiler-generated auxiliaries. The fix uses noncomputable definitions and explicit natural-number cases. We kept only the 144 outputs of the freshly completed first stage, verified their source and output digests and copied them into an empty build directory. All 23 second-stage modules were rebuilt there. [The record](verification/check.txt) retains the first-stage command transcript, the handoff and the complete final checks. A new run of `verify.py` compiles both stages without this handoff. The output hashes of compiled files at the handoff are local diagnostics. Reproduction does not require identical binary files.

* 167 project modules compiled with warnings as errors. [Audit.lean](Audit.lean) prints key definitions, types and transitive axioms for all 687 explicitly named public theorem and lemma commands, including inherited results. 101 are in `Rainbow.Core88`.
* 3,020 distinct declarations passed the aggregate transitive audit. The union is `propext`, `Quot.sound` and `Classical.choice`.
* [Replay.lean](Replay.lean) collects all project declarations, refuses project axioms and unsafe or partial declarations, and submits the library afresh to a kernel environment containing only external imports. It checked 2,392 theorem declarations among 3,020 distinct declarations. Two repeated theorem entries had identical types and proof terms. The toolchain and locked external imports are the trust base.
* [inspect_graph.py](inspect_graph.py) is an independent finite diagnostic. Input is a JSON file with `n` and `edges` on vertices numbered from zero. Full search is exponential and limited in the script to 18 vertices. `python inspect_graph.py graph.json --relay` instead searches for directed witnesses. A null result proves nothing about the threshold.

OpenAI Codex contributed to this research and its verification. No independent peer review, global priority or first formalization is claimed. Original code under MIT, paper and documentation under CC BY 4.0. The bundled Mathlib Hall source is Apache-2.0. [Attribution and provenance](NOTICE.md).
