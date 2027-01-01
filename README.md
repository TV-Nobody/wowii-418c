# Conjecture 418c of *Written on the Wall II*

A proof of a strengthening of Conjecture 418c of Graffiti.pc, from E. DeLaViña's list
[*Written on the Wall II*](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html),
with a formalization in Lean 4.

**Theorem 1.** For every finite simple graph $G = (V, E)$ and every $A \subseteq V$,

```math
i(G) \le \alpha(G[V \setminus A]) + |E(G[N(A)])| + |A \cap \ker(G)| .
```

Here $i(G)$ is the independent domination number, $\alpha$ is the independence number, and $N(A)$ is
the set of vertices adjacent to at least one vertex of $A$. An independent set $S$ is *critical* if it
maximizes $|S| - |N(S)|$ among all independent sets, and $\ker(G)$ is the intersection of all critical
independent sets of $G$.

Conjecture 418c states this inequality with $|A \cap I_c|$ in place of $|A \cap \ker(G)|$, for
connected graphs on more than three vertices and with $A$ the set of vertices of minimum degree. The
list does not define $I_c$. Theorem 1 implies the conjecture both when $I_c$ is a critical independent
set and when $I_c$ is the intersection of all maximum independent sets.

## Earlier work

The case in which $I_c$ is the intersection of all maximum independent sets was proved earlier, for
every finite graph and every $A$, by Siddhant Dubey in a
[public worklog](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa) dated
23 July 2026. The note also derives Conjecture 418b, which had already been proved by others; the
references are in the note.

## Files

- [`wowii-418c.pdf`](wowii-418c.pdf): the note, with all proofs.
- [`Wowii418c.lean`](Wowii418c.lean): the Lean 4 formalization.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: build files. They fix Lean 4.37.1 and
  Mathlib v4.37.1.

| Note | Lean |
|---|---|
| Theorem 1 | `theorem1` |
| Corollary 2 | `corollary2` |
| Lemma 3 | `lemma3` |
| Lemma 4 | `lemma4` |
| Conjecture 418c, $I_c$ a critical independent set | `conjecture418c_critical` |
| Conjecture 418c, $I_c$ the intersection of all maximum independent sets | `conjecture418c_core` |

Proposition 5 of the note and its remarks on sharpness and on Conjecture 418b are not formalized.

## Checking the formalization

With [elan](https://github.com/leanprover/elan) installed, run in this directory:

```
lake exe cache get
lake build
```

The build prints the axioms used: `propext`, `Classical.choice` and `Quot.sound`. The file contains no
`sorry`.

## Use of AI

The proofs were found, and the contents of this repository and the programs used for the computations
were written, by Claude (Anthropic) at the author's request. Drafts of the note were checked by ChatGPT
(OpenAI).

## Author

Daoyi Wang, University of British Columbia, wangdaoyi114514@gmail.com
